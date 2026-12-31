defmodule Cordial.Server.Monitor do
  @moduledoc """
  Layer 2 `GenServer` maintaining a long-lived `usbmuxd` `Listen` stream over
  an injected `Cordial.Transport` and `Cordial.Codec`, driving
  `Cordial.Machine.DeviceRegistry` and broadcasting hotplug events to
  monitored subscribers.

  Subscriptions are stored in a list of `{pid, tag, mon_ref}` tuples (never
  PID- or reference-keyed maps) scoped by `{caller_pid, tag}` and idempotent on
  duplicate `{caller_pid, tag}`. Calling `subscribe/3` atomically returns the
  current `{:ok, devices}` snapshot and registers `Process.monitor(caller_pid)`
  before any subsequent attach/detach notifications are processed.

  When the `Listen` stream closes or encounters a terminal error, every current
  subscriber is notified once with `{tag, :closed}` (for clean closure) or
  `{tag, {:error, %Cordial.Error{}}}` (for transport, framing, or `usbmuxd`
  errors) and demonitored cleanly. When `:stop_on_close?` is `true`, the server
  also stops with `{:shutdown, %Cordial.Error{}}` so supervisors and monitors
  observe the terminal failure. When `:trap_exit?` is `true`, the server traps
  exits during `init/1` so orderly supervisor shutdown runs `terminate/2` and
  notifies active subscribers with `{tag, :closed}`; when `false` (the default),
  a non-`:normal` exit signal from a linked process terminates the server
  immediately without running `terminate/2`.
  When `:await_listen?` is `true`, opening the stream synchronously waits
  (bounded by `:timeout`, default `5_000` ms) for `usbmuxd`'s initial `Listen`
  `Result` acknowledgement before arming active delivery, applying any
  coalesced initial device events and surfacing `Listen` rejections
  (`:usbmux_error`), premature closure, framing errors, or timeouts directly
  as startup (or `connect/3`) failures. When `:await_listen?` is `false` (the
  default), the server arms active delivery immediately and enters `:starting`
  until `Result` arrives asynchronously.
  """

  use GenServer

  import Cordial.Server.Helpers, only: [get_opt: 3]

  alias Cordial.{Device, Error}
  alias Cordial.Machine.DeviceRegistry
  alias Cordial.Wire.MuxFrame

  @listen_tag 1
  # Default startup budget for connecting and (when `:await_listen?` is true)
  # awaiting the initial `Listen` `Result`.
  @default_timeout 5_000
  # Extra margin given to `GenServer.start_link/3` so `init/1` can hit its own
  # deadline, close the socket, and return `{:stop, %Error{reason: :timeout}}`
  # before OTP's start timer fires. If a custom transport ignores its timeout
  # argument, OTP's start timer kills the initializing process after
  # `timeout + @start_link_timeout_grace` without running
  # `c:Cordial.Transport.close/1` (OS sockets still close on process exit) and
  # `start_link/1` returns `{:error, %Error{reason: :timeout}}` without exiting
  # the caller.
  @start_link_timeout_grace 1_000
  @default_max_frame_size 16 * 1024 * 1024
  @max_u32 0xFFFF_FFFF

  @type phase :: :idle | :starting | :listening | :closed
  @type subscription :: {pid(), term(), reference()}

  @type t :: %__MODULE__{
          transport: module(),
          codec: module(),
          endpoint: Cordial.Transport.endpoint() | nil,
          socket: Cordial.Transport.socket() | nil,
          codec_state: term(),
          registry: DeviceRegistry.t(),
          subscribers: [subscription()],
          phase: phase(),
          error: Error.t() | nil,
          listen_tag: non_neg_integer(),
          stop_on_close?: boolean(),
          await_listen?: boolean(),
          timeout: timeout()
        }

  defstruct [
    :transport,
    :codec,
    :endpoint,
    :socket,
    :codec_state,
    :registry,
    subscribers: [],
    phase: :idle,
    error: nil,
    listen_tag: @listen_tag,
    stop_on_close?: false,
    await_listen?: false,
    timeout: @default_timeout
  ]

  # ---------------------------------------------------------------------------
  # Client API
  # ---------------------------------------------------------------------------

  @doc """
  Starts a `Cordial.Server.Monitor` process.

  ## Options

    * `:transport` (required) — module implementing `Cordial.Transport`.
    * `:codec` (optional, default `Cordial.Codec.Mux`) — module implementing
      `Cordial.Codec`.
    * `:endpoint` (optional, default `nil`) — `usbmuxd` endpoint to connect to
      immediately during `init/1`. When omitted or `nil`, the server starts in
      `:idle` until `connect/3` is called.
    * `:max_frame_size` (optional) — maximum frame size in bytes, passed to
      `c:Cordial.Codec.new/1` (`16..0xFFFF_FFFF`, default 16 MiB).
    * `:stop_on_close?` (optional, default `false`) — when `true`, stop the
      server with `{:shutdown, %Cordial.Error{}}` on terminal stream closure
      after notifying and demonitoring subscribers.
    * `:trap_exit?` (optional, default `false`) — when `true`, calls
      `Process.flag(:trap_exit, true)` during `init/1` so orderly supervisor
      shutdown (such as `Supervisor.terminate_child/2`) runs `terminate/2` and
      delivers `{tag, :closed}` to active subscribers, while ignoring exit
      signals from non-parent linked processes. When `false`, a short-lived
      starter process (such as a `Task`) exiting `:normal` leaves the monitor
      running, while any non-`:normal` exit signal from a linked process
      terminates the monitor immediately without running `terminate/2` (so
      subscribers do not receive `{tag, :closed}` and should `Process.monitor/1`
      the server if they need to observe linked exits).
    * `:await_listen?` (optional, default `false`) — when `true`, opening the
      `Listen` stream synchronously waits for `usbmuxd`'s initial `Listen`
      `Result` acknowledgement (bounded by `:timeout`) before arming active
      delivery and entering `:listening`. Rejections (`:usbmux_error`),
      premature closures, malformed responses, and timeouts close the socket
      and fail `init/1` (or `connect/3`) directly instead of reporting startup
      success before `Listen` is accepted. When `false`, the server enters
      `:starting` immediately and handles the `Listen` `Result` asynchronously.
    * `:timeout` (optional, default `5_000`) — startup budget in milliseconds
      or `:infinity`. Bounds `c:Cordial.Transport.connect/2` when
      `:await_listen?` is `false` (leaving `c:Cordial.Transport.send/3` at
      `:infinity`), or the combined `connect`, `Listen` send, and initial
      `Listen` `Result` wait when `:await_listen?` is `true`. In either mode,
      `GenServer.start_link/3` also caps total `init/1` time at
      `timeout + 1_000` ms (for finite timeouts) as a safety net for transports
      that ignore timeouts; if that fallback fires, OTP kills the initializing
      process and `start_link/1` returns `{:error, %Cordial.Error{reason:
      :timeout}}` without sending an exit signal to the caller. `timeout: 0`
      succeeds only if the transport completes without waiting;
      `timeout: :infinity` disables both the handshake deadline and the
      `start_link/3` timer (with `trap_exit?: true` under a supervisor, a
      stalled peer blocks startup until killed).
    * `:connect_notify` (optional, default `nil`) — `{pid, ref}` tuple used for
      asynchronous startup connection. Requires `:endpoint` to be non-`nil`.
      When set, `init/1` returns immediately with a `{:continue, ...}` step
      that opens the stream and sends `{ref, :connected}` or
      `{ref, {:connect_error, %Cordial.Error{}}}` to `pid` without blocking the
      caller or supervisor.
    * `:name` (optional) — `GenServer` registration name.
  """
  @spec start_link(keyword()) :: GenServer.on_start()
  def start_link(opts) when is_list(opts) do
    gen_timeout = start_link_timeout(get_opt(opts, :timeout, @default_timeout))

    gen_opts =
      case get_opt(opts, :name, nil) do
        nil -> [timeout: gen_timeout]
        name -> [name: name, timeout: gen_timeout]
      end

    case GenServer.start_link(__MODULE__, opts, gen_opts) do
      {:error, :timeout} -> {:error, Error.new(:timeout)}
      other -> other
    end
  end

  defp start_link_timeout(:infinity), do: :infinity

  defp start_link_timeout(timeout) when is_integer(timeout) and timeout >= 0 do
    timeout + @start_link_timeout_grace
  end

  defp start_link_timeout(_invalid), do: @default_timeout

  @doc """
  Connects an `:idle` monitor to `endpoint`, sends the `usbmuxd` `Listen`
  request, and arms active-once delivery on the stream.

  When `:await_listen?` is `true`, also waits for `usbmuxd`'s initial `Listen`
  `Result` acknowledgement before arming active delivery and returning `:ok`,
  returning `{:error, %Error{}}` on rejection, closure, framing error, or
  timeout. The effective handshake budget is the smaller of the server's
  configured `:timeout` and `timeout`, and the `GenServer.call/3` timeout
  includes a grace margin so a handshake timeout returns
  `{:error, %Cordial.Error{reason: :timeout}}` rather than exiting the caller.
  """
  @spec connect(GenServer.server(), Cordial.Transport.endpoint(), timeout()) ::
          :ok | {:error, Error.t()}
  def connect(server, endpoint, timeout \\ @default_timeout)
      when timeout == :infinity or (is_integer(timeout) and timeout >= 0) do
    GenServer.call(server, {:connect, endpoint, timeout}, start_link_timeout(timeout))
  end

  @doc """
  Returns the current list of tracked `%Cordial.Device{}` structs.
  """
  @spec devices(GenServer.server(), timeout()) :: {:ok, [Device.t()]} | {:error, Error.t()}
  def devices(server, timeout \\ 5_000) do
    GenServer.call(server, :devices, timeout)
  end

  @doc """
  Atomically returns the current `{:ok, devices}` list and registers the calling
  process under `tag` to receive `{tag, {:attached, %Cordial.Device{}}}`,
  `{tag, {:detached, %Cordial.Device{}}}`, `{tag, :closed}`, and
  `{tag, {:error, %Cordial.Error{}}}` notifications.

  Subscriptions are scoped by `{caller_pid, tag}` and idempotent for duplicate
  `{caller_pid, tag}` pairs.
  """
  @spec subscribe(GenServer.server(), term(), timeout()) ::
          {:ok, [Device.t()]} | {:error, Error.t()}
  def subscribe(server, tag, timeout \\ 5_000) do
    GenServer.call(server, {:subscribe, tag}, timeout)
  end

  @doc """
  Removes the calling process's subscription for `tag` and demonitors it with
  `[:flush]`. Idempotent if `{caller_pid, tag}` is not currently subscribed.
  """
  @spec unsubscribe(GenServer.server(), term(), timeout()) :: :ok
  def unsubscribe(server, tag, timeout \\ 5_000) do
    GenServer.call(server, {:unsubscribe, tag}, timeout)
  end

  # ---------------------------------------------------------------------------
  # GenServer callbacks
  # ---------------------------------------------------------------------------

  @impl GenServer
  def init(opts) when is_list(opts) do
    transport = get_opt(opts, :transport, nil)
    codec = get_opt(opts, :codec, Cordial.Codec.Mux)
    endpoint = get_opt(opts, :endpoint, nil)
    max_frame_size = get_opt(opts, :max_frame_size, @default_max_frame_size)
    stop_on_close? = get_opt(opts, :stop_on_close?, false)
    trap_exit? = get_opt(opts, :trap_exit?, false)
    await_listen? = get_opt(opts, :await_listen?, false)
    timeout = get_opt(opts, :timeout, @default_timeout)
    connect_notify = get_opt(opts, :connect_notify, nil)

    cond do
      not is_atom(transport) or transport == nil ->
        {:stop, Error.new(:invalid_option, {:transport, transport})}

      not is_atom(codec) or codec == nil ->
        {:stop, Error.new(:invalid_option, {:codec, codec})}

      not is_integer(max_frame_size) or max_frame_size < MuxFrame.header_size() or
          max_frame_size > @max_u32 ->
        {:stop, Error.new(:invalid_option, {:max_frame_size, max_frame_size})}

      not is_boolean(stop_on_close?) ->
        {:stop, Error.new(:invalid_option, {:stop_on_close?, stop_on_close?})}

      not is_boolean(trap_exit?) ->
        {:stop, Error.new(:invalid_option, {:trap_exit?, trap_exit?})}

      not is_boolean(await_listen?) ->
        {:stop, Error.new(:invalid_option, {:await_listen?, await_listen?})}

      timeout != :infinity and not (is_integer(timeout) and timeout >= 0) ->
        {:stop, Error.new(:invalid_option, {:timeout, timeout})}

      not valid_connect_notify?(connect_notify, endpoint) ->
        {:stop, Error.new(:invalid_option, {:connect_notify, connect_notify})}

      true ->
        if trap_exit? do
          Process.flag(:trap_exit, true)
        end

        state = %__MODULE__{
          transport: transport,
          codec: codec,
          endpoint: endpoint,
          socket: nil,
          codec_state: codec.new(max_frame_size),
          registry: DeviceRegistry.new(),
          subscribers: [],
          phase: :idle,
          error: nil,
          listen_tag: @listen_tag,
          stop_on_close?: stop_on_close?,
          await_listen?: await_listen?,
          timeout: timeout
        }

        cond do
          endpoint == nil ->
            {:ok, state}

          connect_notify != nil ->
            {reply_to, ref} = connect_notify
            {:ok, state, {:continue, {:connect, endpoint, reply_to, ref}}}

          true ->
            case open_stream(state, endpoint) do
              {:ok, next_state} -> {:ok, next_state}
              {:error, err, _closed_state} -> {:stop, err}
            end
        end
    end
  end

  def init(invalid) do
    {:stop, Error.new(:invalid_option, invalid)}
  end

  @impl GenServer
  def handle_continue({:connect, endpoint, reply_to, ref}, state) do
    case open_stream(state, endpoint) do
      {:ok, next_state} ->
        Kernel.send(reply_to, {ref, :connected})
        {:noreply, next_state}

      {:error, err, closed_state} ->
        Kernel.send(reply_to, {ref, {:connect_error, err}})

        if closed_state.stop_on_close? do
          {:stop, {:shutdown, err}, closed_state}
        else
          {:noreply, closed_state}
        end
    end
  end

  @impl GenServer
  def handle_call({:connect, endpoint, call_timeout}, _from, state) do
    handle_connect(endpoint, call_timeout, state)
  end

  def handle_call(:devices, _from, %__MODULE__{phase: phase} = state)
      when phase in [:starting, :listening] do
    {:reply, {:ok, DeviceRegistry.list(state.registry)}, state}
  end

  def handle_call(:devices, _from, %__MODULE__{phase: :idle} = state) do
    {:reply, {:error, Error.new(:invalid_state, :idle)}, state}
  end

  def handle_call(:devices, _from, %__MODULE__{phase: :closed} = state) do
    {:reply, {:error, closed_error(state)}, state}
  end

  def handle_call({:subscribe, tag}, {caller_pid, _call_ref}, %__MODULE__{phase: phase} = state)
      when phase in [:starting, :listening] do
    devices = DeviceRegistry.list(state.registry)

    if has_subscription?(state.subscribers, caller_pid, tag) do
      {:reply, {:ok, devices}, state}
    else
      mon_ref = Process.monitor(caller_pid)
      next_subs = [{caller_pid, tag, mon_ref} | state.subscribers]
      {:reply, {:ok, devices}, %{state | subscribers: next_subs}}
    end
  end

  def handle_call({:subscribe, _tag}, _from, %__MODULE__{phase: :idle} = state) do
    {:reply, {:error, Error.new(:invalid_state, :idle)}, state}
  end

  def handle_call({:subscribe, _tag}, _from, %__MODULE__{phase: :closed} = state) do
    {:reply, {:error, closed_error(state)}, state}
  end

  def handle_call({:unsubscribe, tag}, {caller_pid, _call_ref}, state) do
    case pop_subscription(state.subscribers, caller_pid, tag) do
      {:ok, mon_ref, next_subs} ->
        Process.demonitor(mon_ref, [:flush])
        {:reply, :ok, %{state | subscribers: next_subs}}

      :not_found ->
        {:reply, :ok, state}
    end
  end

  @impl GenServer
  def handle_info({:DOWN, mon_ref, :process, pid, _reason}, state) do
    if has_monitor?(state.subscribers, pid, mon_ref) do
      next_subs = remove_pid_subscriptions(state.subscribers, pid, mon_ref)
      {:noreply, %{state | subscribers: next_subs}}
    else
      {:noreply, state}
    end
  end

  def handle_info(_msg, %__MODULE__{socket: nil} = state) do
    {:noreply, state}
  end

  def handle_info(msg, %__MODULE__{transport: transport, socket: sock} = state) do
    case transport.handle_msg(msg, sock) do
      {:data, data} ->
        handle_transport_data(state, data)

      :closed ->
        close_and_finish(state, Error.new(:closed))

      {:error, reason} ->
        close_and_finish(state, Error.from_reason(reason))

      :ignore ->
        {:noreply, state}
    end
  end

  @impl GenServer
  def terminate(_reason, %__MODULE__{
        transport: transport,
        socket: sock,
        subscribers: subscribers,
        phase: phase
      }) do
    if phase == :starting or phase == :listening do
      notify_and_demonitor(subscribers, :closed)
    end

    if sock != nil do
      :ok = transport.close(sock)
    end

    :ok
  end

  # ---------------------------------------------------------------------------
  # Stream lifecycle & frame handling
  # ---------------------------------------------------------------------------

  defp handle_connect(endpoint, call_timeout, %__MODULE__{phase: :idle} = state) do
    effective_timeout = min_timeout(state.timeout, call_timeout)

    case open_stream(%{state | timeout: effective_timeout}, endpoint) do
      {:ok, next_state} ->
        {:reply, :ok, %{next_state | timeout: state.timeout}}

      {:error, err, closed_state} ->
        closed_state = %{closed_state | timeout: state.timeout}

        if closed_state.stop_on_close? do
          {:stop, {:shutdown, err}, {:error, err}, closed_state}
        else
          {:reply, {:error, err}, closed_state}
        end
    end
  end

  defp handle_connect(_endpoint, _call_timeout, %__MODULE__{phase: :closed} = state) do
    {:reply, {:error, closed_error(state)}, state}
  end

  defp handle_connect(_endpoint, _call_timeout, %__MODULE__{phase: phase} = state) do
    {:reply, {:error, Error.new(:invalid_state, phase)}, state}
  end

  defp open_stream(%__MODULE__{await_listen?: true} = state, endpoint) do
    open_stream_sync(state, endpoint)
  end

  defp open_stream(%__MODULE__{} = state, endpoint) do
    open_stream_async(state, endpoint)
  end

  defp open_stream_async(%__MODULE__{transport: transport, codec: codec} = state, endpoint) do
    case transport.connect(endpoint, state.timeout) do
      {:ok, sock} ->
        with {:ok, frame} <- codec.encode(listen_message(state.listen_tag)),
             :ok <- send_frame(transport, sock, frame, :infinity),
             :ok <- arm_socket(transport, sock) do
          {:ok, %{state | endpoint: endpoint, socket: sock, phase: :starting, error: nil}}
        else
          {:error, err} ->
            :ok = transport.close(sock)

            {:error, err, %{state | endpoint: endpoint, socket: nil, phase: :closed, error: err}}
        end

      {:error, reason} ->
        err = Error.from_reason(reason)
        {:error, err, %{state | endpoint: endpoint, socket: nil, phase: :closed, error: err}}
    end
  end

  defp open_stream_sync(%__MODULE__{transport: transport, codec: codec} = state, endpoint) do
    deadline = new_deadline(state.timeout)

    case transport.connect(endpoint, remaining_ms(deadline)) do
      {:ok, sock} ->
        starting_state = %{state | endpoint: endpoint, socket: sock, phase: :starting, error: nil}

        with {:ok, frame} <- codec.encode(listen_message(state.listen_tag)),
             :ok <- send_frame(transport, sock, frame, remaining_ms(deadline)),
             {:ok, listening_state} <- await_listen_response(starting_state, deadline),
             :ok <- arm_socket(transport, sock) do
          {:ok, listening_state}
        else
          {:error, err} ->
            :ok = transport.close(sock)

            {:error, err, %{state | endpoint: endpoint, socket: nil, phase: :closed, error: err}}
        end

      {:error, reason} ->
        err = Error.from_reason(reason)
        {:error, err, %{state | endpoint: endpoint, socket: nil, phase: :closed, error: err}}
    end
  end

  defp await_listen_response(%__MODULE__{transport: transport, socket: sock} = state, deadline) do
    case recv_chunk(transport, sock, remaining_ms(deadline)) do
      {:ok, data} ->
        case decode_listen_chunk(state, data) do
          {:listening, next_state} ->
            {:ok, next_state}

          {:starting, next_state} ->
            if deadline_expired?(deadline) do
              {:error, Error.new(:timeout)}
            else
              await_listen_response(next_state, deadline)
            end

          {:close, err} ->
            {:error, err}
        end

      {:error, err} ->
        {:error, err}
    end
  end

  defp decode_listen_chunk(%__MODULE__{codec: codec} = state, data) do
    case codec.decode(state.codec_state, data) do
      {:ok, messages, codec_state} ->
        case apply_messages(messages, %{state | codec_state: codec_state}) do
          {:ok, %__MODULE__{phase: :listening} = next_state} ->
            {:listening, next_state}

          {:ok, %__MODULE__{phase: :starting} = next_state} ->
            {:starting, next_state}

          {:close, _next_state, err} ->
            {:close, err}
        end

      {:error, messages, err} ->
        case apply_messages(messages, state) do
          {:ok, _next_state} -> {:close, err}
          {:close, _next_state, message_err} -> {:close, message_err}
        end
    end
  end

  defp listen_message(tag) do
    %{
      tag: tag,
      payload: %{
        "MessageType" => "Listen",
        "ProgName" => "cordial",
        "ClientVersionString" => "cordial"
      }
    }
  end

  defp send_frame(transport, sock, frame, timeout) do
    case transport.send(sock, frame, timeout) do
      :ok -> :ok
      {:error, reason} -> {:error, Error.from_reason(reason)}
    end
  end

  defp recv_chunk(transport, sock, timeout) do
    case transport.recv(sock, 0, timeout) do
      {:ok, data} -> {:ok, data}
      {:error, reason} -> {:error, Error.from_reason(reason)}
    end
  end

  defp min_timeout(:infinity, b), do: b
  defp min_timeout(a, :infinity), do: a
  defp min_timeout(a, b) when a <= b, do: a
  defp min_timeout(_a, b), do: b

  defp new_deadline(:infinity), do: :infinity
  defp new_deadline(timeout), do: :erlang.monotonic_time(:millisecond) + timeout

  defp remaining_ms(:infinity), do: :infinity

  defp remaining_ms(deadline) do
    diff = deadline - :erlang.monotonic_time(:millisecond)
    if diff > 0, do: diff, else: 0
  end

  defp deadline_expired?(:infinity), do: false
  defp deadline_expired?(deadline), do: :erlang.monotonic_time(:millisecond) >= deadline

  # Not `Cordial.Server.Helpers.arm_socket/2`: Monitor reports a bare
  # `:timeout` as `%Cordial.Error{reason: :timeout}`.
  defp arm_socket(transport, sock) do
    case transport.setopts(sock, active: :once) do
      :ok -> :ok
      {:error, reason} -> {:error, Error.from_reason(reason)}
    end
  end

  defp handle_transport_data(%__MODULE__{codec: codec} = state, data) do
    case codec.decode(state.codec_state, data) do
      {:ok, messages, codec_state} ->
        finish_frame_processing(apply_messages(messages, %{state | codec_state: codec_state}))

      {:error, messages, err} ->
        case apply_messages(messages, state) do
          {:ok, next_state} ->
            close_and_finish(next_state, err)

          {:close, next_state, message_err} ->
            close_and_finish(next_state, message_err)
        end
    end
  end

  defp finish_frame_processing({:ok, next_state}) do
    case arm_socket(next_state.transport, next_state.socket) do
      :ok -> {:noreply, next_state}
      {:error, err} -> close_and_finish(next_state, err)
    end
  end

  defp finish_frame_processing({:close, next_state, err}) do
    close_and_finish(next_state, err)
  end

  defp apply_messages([], state), do: {:ok, state}

  defp apply_messages([message | rest], state) do
    case apply_message(state, message) do
      {:ok, next_state} -> apply_messages(rest, next_state)
      {:close, _state, _err} = close -> close
    end
  end

  defp apply_message(%__MODULE__{phase: :starting, listen_tag: expected_tag} = state, message) do
    case message do
      %{tag: tag, payload: %{"MessageType" => msg_type, "Number" => code}}
      when tag == expected_tag and is_integer(code) ->
        cond do
          msg_type == "Result" and code == 0 ->
            {:ok, %{state | phase: :listening}}

          msg_type == "Result" ->
            {:close, state, Error.new(:usbmux_error, MuxFrame.result_reason(code))}

          true ->
            {:close, state, Error.new(:invalid_frame, :unexpected_listen_response)}
        end

      _unexpected ->
        {:close, state, Error.new(:invalid_frame, :unexpected_listen_response)}
    end
  end

  defp apply_message(%__MODULE__{phase: :listening} = state, %{payload: payload})
       when is_map(payload) do
    origin = %{endpoint: state.endpoint, transport: state.transport}

    case DeviceRegistry.apply_event(state.registry, payload, origin) do
      {:attached, %Device{} = device, next_reg} ->
        broadcast(state.subscribers, {:attached, device})
        {:ok, %{state | registry: next_reg}}

      {:detached, %Device{} = device, next_reg} ->
        broadcast(state.subscribers, {:detached, device})
        {:ok, %{state | registry: next_reg}}

      {:detached, nil, next_reg} ->
        {:ok, %{state | registry: next_reg}}

      {:ignore, next_reg} ->
        {:ok, %{state | registry: next_reg}}
    end
  end

  defp apply_message(%__MODULE__{phase: :listening} = state, _unexpected) do
    {:close, state, Error.new(:invalid_frame, :unexpected_listen_message)}
  end

  defp close_and_finish(state, err) do
    closed_state = close_stream(state, err)

    if closed_state.stop_on_close? do
      {:stop, {:shutdown, err}, closed_state}
    else
      {:noreply, closed_state}
    end
  end

  defp close_stream(
         %__MODULE__{
           transport: transport,
           socket: sock,
           subscribers: subscribers
         } = state,
         err
       ) do
    if sock != nil do
      :ok = transport.close(sock)
    end

    notify_and_demonitor(subscribers, terminal_event(err))

    %{
      state
      | socket: nil,
        subscribers: [],
        phase: :closed,
        error: err
    }
  end

  defp terminal_event(%Error{reason: :closed}), do: :closed
  defp terminal_event(%Error{} = err), do: {:error, err}

  defp valid_connect_notify?(nil, _endpoint), do: true

  defp valid_connect_notify?({pid, ref}, endpoint)
       when is_pid(pid) and is_reference(ref) and endpoint != nil,
       do: true

  defp valid_connect_notify?(_other, _endpoint), do: false

  defp closed_error(%__MODULE__{error: %Error{} = err}), do: err
  defp closed_error(_state), do: Error.new(:closed)

  # ---------------------------------------------------------------------------
  # Subscription list helpers (plain recursion; no PID/ref-keyed maps)
  # ---------------------------------------------------------------------------

  defp broadcast([], _event), do: :ok

  defp broadcast([{pid, tag, _mon_ref} | rest], event) do
    Kernel.send(pid, {tag, event})
    broadcast(rest, event)
  end

  defp notify_and_demonitor([], _event), do: :ok

  defp notify_and_demonitor([{pid, tag, mon_ref} | rest], event) do
    Kernel.send(pid, {tag, event})
    Process.demonitor(mon_ref, [:flush])
    notify_and_demonitor(rest, event)
  end

  defp has_subscription?([], _pid, _tag), do: false
  defp has_subscription?([{pid, tag, _mon_ref} | _rest], pid, tag), do: true
  defp has_subscription?([_other | rest], pid, tag), do: has_subscription?(rest, pid, tag)

  defp pop_subscription([], _pid, _tag), do: :not_found
  defp pop_subscription([{pid, tag, mon_ref} | rest], pid, tag), do: {:ok, mon_ref, rest}

  defp pop_subscription([entry | rest], pid, tag) do
    case pop_subscription(rest, pid, tag) do
      {:ok, mon_ref, next_rest} -> {:ok, mon_ref, [entry | next_rest]}
      :not_found -> :not_found
    end
  end

  defp has_monitor?([], _pid, _mon_ref), do: false
  defp has_monitor?([{pid, _tag, mon_ref} | _rest], pid, mon_ref), do: true
  defp has_monitor?([_other | rest], pid, mon_ref), do: has_monitor?(rest, pid, mon_ref)

  defp remove_pid_subscriptions([], _pid, _fired_ref), do: []

  defp remove_pid_subscriptions([{pid, _tag, fired_ref} | rest], pid, fired_ref) do
    remove_pid_subscriptions(rest, pid, fired_ref)
  end

  defp remove_pid_subscriptions([{pid, _tag, other_ref} | rest], pid, fired_ref) do
    Process.demonitor(other_ref, [:flush])
    remove_pid_subscriptions(rest, pid, fired_ref)
  end

  defp remove_pid_subscriptions([entry | rest], pid, fired_ref) do
    [entry | remove_pid_subscriptions(rest, pid, fired_ref)]
  end
end
