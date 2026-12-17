defmodule Cordial.Server.LockdownConn do
  @moduledoc """
  Layer 2 `GenServer` driving `Cordial.Machine.Lockdown` over an injected
  `Cordial.Transport` and `Cordial.Codec`, backed by `Cordial.Wire.Buffer`
  (`:length` framing) for binary wire transports.

  Translates client calls (`query_type`, `get_value`, `pair`, `validate_pair`,
  `unpair`, `start_session`, `start_service`, `stop_session`), incoming
  transport frames, TLS upgrades, and disconnect/error events through
  `Cordial.Machine.Lockdown.step/2`, keeping `pair_record` completely opaque.

  Also carries an opaque `meta` term for its owner (`Cordial.Lockdown` keeps
  the connection's device, endpoint, and cached pair record there), readable
  with `meta/2` and replaceable with `put_meta/3`.
  """

  use GenServer

  alias Cordial.Error
  alias Cordial.Machine.Lockdown
  alias Cordial.Wire.{Buffer, LengthFrame}

  @default_max_frame_size 16 * 1024 * 1024
  @max_u32 0xFFFF_FFFF

  @type t :: %__MODULE__{
          transport: module(),
          codec: module(),
          socket: Cordial.Transport.socket() | nil,
          buffer: Buffer.t(),
          machine: Lockdown.t(),
          timers: [{GenServer.from(), reference()}],
          meta: term()
        }

  defstruct [
    :transport,
    :codec,
    :socket,
    :buffer,
    machine: %Lockdown{},
    timers: [],
    meta: nil
  ]

  # ---------------------------------------------------------------------------
  # Client API
  # ---------------------------------------------------------------------------

  @doc """
  Starts a `Cordial.Server.LockdownConn` process.

  ## Options

    * `:transport` (required) — module implementing `Cordial.Transport`.
    * `:codec` (optional, default `Cordial.Codec.Length`) — module implementing
      `Cordial.Codec`.
    * `:endpoint` (optional, default `nil`) — transport endpoint to connect to
      immediately during `init/1`. For an already-connected socket, start without
      `:endpoint`, transfer ownership via `transport.controlling_process(sock, pid)`,
      and call `attach/3`.
    * `:max_frame_size` (optional) — maximum `:length` payload size in bytes
      for `Cordial.Wire.Buffer` and `c:Cordial.Codec.decode/2`
      (`0..0xFFFF_FFFF`, default 16 MiB).
    * `:meta` (optional, default `nil`) — opaque term returned by `meta/2`.
    * `:name` (optional) — `GenServer` registration name.
  """
  @spec start_link(keyword()) :: GenServer.on_start()
  def start_link(opts) when is_list(opts) do
    case get_opt(opts, :name, nil) do
      nil -> GenServer.start_link(__MODULE__, opts)
      name -> GenServer.start_link(__MODULE__, opts, name: name)
    end
  end

  @doc """
  Connects an unconnected `LockdownConn` to `endpoint` and arms active-once
  delivery on the socket.
  """
  @spec connect(GenServer.server(), Cordial.Transport.endpoint(), timeout()) ::
          :ok | {:error, Error.t()}
  def connect(server, endpoint, timeout \\ 5_000) do
    GenServer.call(server, {:connect, endpoint}, timeout)
  end

  @doc """
  Attaches an already-connected `socket` (already owned by `server`) and arms
  active-once delivery on it.
  """
  @spec attach(GenServer.server(), Cordial.Transport.socket(), timeout()) ::
          :ok | {:error, Error.t()}
  def attach(server, socket, timeout \\ 5_000) do
    GenServer.call(server, {:attach, socket}, timeout)
  end

  @doc """
  Sends a `QueryType` request.
  """
  @spec query_type(GenServer.server(), timeout()) :: {:ok, String.t()} | {:error, Error.t()}
  def query_type(server, timeout \\ 5_000) do
    call_protocol(server, :query_type, timeout)
  end

  @doc """
  Sends a `GetValue` request with optional `:domain` and `:key` options.
  """
  @spec get_value(GenServer.server(), keyword(), timeout()) ::
          {:ok, term()} | {:error, Error.t()}
  def get_value(server, opts \\ [], timeout \\ 5_000) when is_list(opts) do
    domain = get_opt(opts, :domain, nil)
    key = get_opt(opts, :key, nil)
    call_protocol(server, {:get_value, domain, key}, timeout)
  end

  @doc """
  Sends a `Pair` request with an opaque `pair_record`.
  """
  @spec pair(GenServer.server(), term(), timeout()) :: {:ok, map()} | {:error, Error.t()}
  def pair(server, pair_record, timeout \\ 5_000) do
    call_protocol(server, {:pair, pair_record}, timeout)
  end

  @doc """
  Sends a `ValidatePair` request with an opaque `pair_record`.
  """
  @spec validate_pair(GenServer.server(), term(), timeout()) :: :ok | {:error, Error.t()}
  def validate_pair(server, pair_record, timeout \\ 5_000) do
    call_protocol(server, {:validate_pair, pair_record}, timeout)
  end

  @doc """
  Sends an `Unpair` request with an opaque `pair_record`.
  """
  @spec unpair(GenServer.server(), term(), timeout()) :: :ok | {:error, Error.t()}
  def unpair(server, pair_record, timeout \\ 5_000) do
    call_protocol(server, {:unpair, pair_record}, timeout)
  end

  @doc """
  Sends a `StartSession` request with `host_id`, `system_buid`, and an opaque
  `pair_record` used if `lockdownd` requests a mid-stream TLS upgrade.
  """
  @spec start_session(GenServer.server(), String.t(), String.t(), term(), timeout()) ::
          :ok | {:error, Error.t()}
  def start_session(server, host_id, system_buid, pair_record, timeout \\ 5_000) do
    call_protocol(server, {:start_session, host_id, system_buid, pair_record}, timeout)
  end

  @doc """
  Sends a `StartService` request for `service_name`. Requires an active session.
  """
  @spec start_service(GenServer.server(), String.t(), timeout()) ::
          {:ok, %{port: :inet.port_number(), ssl?: boolean()}} | {:error, Error.t()}
  def start_service(server, service_name, timeout \\ 5_000) do
    call_protocol(server, {:start_service, service_name}, timeout)
  end

  @doc """
  Sends a `StopSession` request for the active session.
  """
  @spec stop_session(GenServer.server(), timeout()) :: :ok | {:error, Error.t()}
  def stop_session(server, timeout \\ 5_000) do
    call_protocol(server, :stop_session, timeout)
  end

  @doc """
  Returns the current `Cordial.Machine.Lockdown` protocol phase without
  mutating server state.
  """
  @spec phase(GenServer.server(), timeout()) :: {:ok, Lockdown.phase()}
  def phase(server, timeout \\ 5_000) do
    GenServer.call(server, :phase, timeout)
  end

  @doc """
  Returns the opaque `meta` term.
  """
  @spec meta(GenServer.server(), timeout()) :: {:ok, term()}
  def meta(server, timeout \\ 5_000) do
    GenServer.call(server, :meta, timeout)
  end

  @doc """
  Replaces the opaque `meta` term.
  """
  @spec put_meta(GenServer.server(), term(), timeout()) :: :ok
  def put_meta(server, meta, timeout \\ 5_000) do
    GenServer.call(server, {:put_meta, meta}, timeout)
  end

  @doc """
  Stops the `LockdownConn` process cleanly, replying `:closed` to any waiting
  callers and closing its transport socket if open.
  """
  @spec stop(GenServer.server(), timeout()) :: :ok
  def stop(server, timeout \\ 5_000) do
    GenServer.stop(server, :normal, timeout)
  end

  defp call_protocol(server, request, :infinity) do
    GenServer.call(server, {:request, request, :infinity}, :infinity)
  end

  defp call_protocol(server, request, timeout) when is_integer(timeout) and timeout >= 0 do
    GenServer.call(server, {:request, request, timeout}, timeout)
  catch
    :exit, {:timeout, _} -> {:error, Error.new(:timeout)}
  end

  # ---------------------------------------------------------------------------
  # GenServer callbacks
  # ---------------------------------------------------------------------------

  @impl GenServer
  def init(opts) when is_list(opts) do
    transport = get_opt(opts, :transport, nil)
    codec = get_opt(opts, :codec, Cordial.Codec.Length)
    endpoint = get_opt(opts, :endpoint, nil)
    max_frame_size = get_opt(opts, :max_frame_size, @default_max_frame_size)
    meta = get_opt(opts, :meta, nil)

    cond do
      not is_atom(transport) or transport == nil ->
        {:stop, Error.new(:invalid_option, {:transport, transport})}

      not is_atom(codec) or codec == nil ->
        {:stop, Error.new(:invalid_option, {:codec, codec})}

      not is_integer(max_frame_size) or max_frame_size < 0 or max_frame_size > @max_u32 ->
        {:stop, Error.new(:invalid_option, {:max_frame_size, max_frame_size})}

      true ->
        state = %__MODULE__{
          transport: transport,
          codec: codec,
          socket: nil,
          buffer: Buffer.new(:length, max_frame_size),
          machine: Lockdown.new(),
          timers: [],
          meta: meta
        }

        if endpoint != nil do
          case open_connection(state, endpoint) do
            {:ok, next_state} -> {:ok, next_state}
            {:error, err, _closed_state} -> {:stop, err}
          end
        else
          {:ok, state}
        end
    end
  end

  def init(invalid) do
    {:stop, Error.new(:invalid_option, invalid)}
  end

  @impl GenServer
  def handle_call(
        {:connect, endpoint},
        _from,
        %__MODULE__{socket: nil, machine: %Lockdown{phase: :connected}} = state
      ) do
    case open_connection(state, endpoint) do
      {:ok, next_state} ->
        {:reply, :ok, next_state}

      {:error, err, closed_state} ->
        {:reply, {:error, err}, closed_state}
    end
  end

  def handle_call(
        {:connect, _endpoint},
        _from,
        %__MODULE__{machine: %Lockdown{phase: :closed}} = state
      ) do
    {:reply, {:error, Error.new(:closed)}, state}
  end

  def handle_call(
        {:connect, _endpoint},
        _from,
        %__MODULE__{machine: %Lockdown{phase: phase}} = state
      ) do
    {:reply, {:error, Error.new(:invalid_state, phase)}, state}
  end

  def handle_call(
        {:attach, sock},
        _from,
        %__MODULE__{socket: nil, machine: %Lockdown{phase: :connected}} = state
      ) do
    case attach_socket(state, sock) do
      {:ok, next_state} ->
        {:reply, :ok, next_state}

      {:error, err, closed_state} ->
        {:reply, {:error, err}, closed_state}
    end
  end

  def handle_call(
        {:attach, _sock},
        _from,
        %__MODULE__{machine: %Lockdown{phase: :closed}} = state
      ) do
    {:reply, {:error, Error.new(:closed)}, state}
  end

  def handle_call({:attach, _sock}, _from, %__MODULE__{machine: %Lockdown{phase: phase}} = state) do
    {:reply, {:error, Error.new(:invalid_state, phase)}, state}
  end

  def handle_call(:phase, _from, %__MODULE__{machine: %Lockdown{phase: phase}} = state) do
    {:reply, {:ok, phase}, state}
  end

  def handle_call(:meta, _from, %__MODULE__{meta: meta} = state) do
    {:reply, {:ok, meta}, state}
  end

  def handle_call({:put_meta, meta}, _from, %__MODULE__{} = state) do
    {:reply, :ok, %{state | meta: meta}}
  end

  def handle_call({:request, request, timeout}, from, state) do
    if protocol_request?(request) and valid_timeout?(timeout) do
      handle_protocol_call(request, timeout, from, state)
    else
      {:reply, {:error, Error.new(:invalid_request, {:request, request, timeout})}, state}
    end
  end

  def handle_call(request, from, state) do
    if protocol_request?(request) do
      handle_protocol_call(request, :infinity, from, state)
    else
      {:reply, {:error, Error.new(:invalid_request, request)}, state}
    end
  end

  defp handle_protocol_call(
         request,
         _timeout,
         from,
         %__MODULE__{machine: %Lockdown{phase: :closed}} = state
       ) do
    case step_and_execute(state, {:call, from, request}) do
      {:ok, next_state} ->
        {:noreply, next_state}

      {:closed, next_state} ->
        {:noreply, next_state}

      {:upgrade_tls, pair_record, next_state} ->
        {:noreply, next_state, {:continue, {:upgrade_tls, pair_record}}}
    end
  end

  defp handle_protocol_call(_request, _timeout, _from, %__MODULE__{socket: nil} = state) do
    {:reply, {:error, Error.new(:invalid_state, :not_connected)}, state}
  end

  defp handle_protocol_call(request, timeout, from, state) do
    case step_and_execute(state, {:call, from, request}) do
      {:ok, next_state} ->
        {:noreply, maybe_arm_timer(next_state, from, timeout)}

      {:closed, next_state} ->
        {:noreply, next_state}

      {:upgrade_tls, pair_record, next_state} ->
        {:noreply, maybe_arm_timer(next_state, from, timeout),
         {:continue, {:upgrade_tls, pair_record}}}
    end
  end

  @impl GenServer
  def handle_continue(
        {:upgrade_tls, pair_record},
        %__MODULE__{
          socket: sock,
          transport: transport,
          machine: %Lockdown{phase: :upgrading_tls, pending: {from, :upgrading_tls}}
        } = state
      )
      when sock != nil do
    case take_tls_upgrade_budget(state, from) do
      {:expired, next_state} ->
        {:noreply, fail_terminal(next_state, {:timeout, from})}

      {:ok, timeout, deadline_ref, next_state} ->
        run_tls_upgrade(next_state, transport, sock, pair_record, from, timeout, deadline_ref)
    end
  end

  def handle_continue(_other, state) do
    {:noreply, state}
  end

  @impl GenServer
  def handle_info({:request_timeout, from}, %__MODULE__{timers: timers} = state) do
    case pop_timer(timers, from) do
      {:ok, _timer_ref, remaining_timers} ->
        next_state = %{state | timers: remaining_timers}

        case step_and_execute(next_state, {:timeout, from}) do
          {:ok, updated_state} ->
            {:noreply, updated_state}

          {:closed, closed_state} ->
            {:noreply, closed_state}

          {:upgrade_tls, pair_record, upgrading_state} ->
            {:noreply, upgrading_state, {:continue, {:upgrade_tls, pair_record}}}
        end

      :error ->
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
        {:noreply, fail_terminal(state, :closed)}

      {:error, reason} ->
        {:noreply, fail_terminal(state, {:error, reason})}

      :ignore ->
        {:noreply, state}
    end
  end

  @impl GenServer
  def terminate(_reason, %__MODULE__{machine: %Lockdown{} = machine, socket: nil, timers: timers}) do
    cancel_all_timers(timers)
    reply_closed_to_waiters(machine)
    :ok
  end

  def terminate(
        _reason,
        %__MODULE__{
          machine: %Lockdown{} = machine,
          transport: transport,
          socket: sock,
          timers: timers
        }
      ) do
    cancel_all_timers(timers)
    :ok = transport.close(sock)
    reply_closed_to_waiters(machine)
    :ok
  end

  # ---------------------------------------------------------------------------
  # Connection setup & incoming frame decoding
  # ---------------------------------------------------------------------------

  defp open_connection(%__MODULE__{transport: transport} = state, endpoint) do
    case transport.connect(endpoint) do
      {:ok, sock} ->
        attach_socket(state, sock)

      {:error, reason} ->
        err = transport_error(reason)
        {:error, err, fail_terminal(state, error_event(err))}
    end
  end

  defp attach_socket(%__MODULE__{transport: transport} = state, sock) do
    case arm_socket(transport, sock) do
      :ok ->
        {:ok, %{state | socket: sock}}

      {:error, err} ->
        :ok = transport.close(sock)
        {:error, err, fail_terminal(%{state | socket: nil}, error_event(err))}
    end
  end

  defp arm_socket(transport, sock) do
    case transport.setopts(sock, active: :once) do
      :ok -> :ok
      {:error, reason} -> {:error, transport_error(reason)}
    end
  end

  defp rearm_or_close(%__MODULE__{socket: nil} = state), do: {:noreply, state}

  defp rearm_or_close(%__MODULE__{machine: %Lockdown{phase: :closed}} = state),
    do: {:noreply, state}

  defp rearm_or_close(%__MODULE__{transport: transport, socket: sock} = state) do
    case arm_socket(transport, sock) do
      :ok -> {:noreply, state}
      {:error, err} -> {:noreply, fail_terminal(state, error_event(err))}
    end
  end

  defp handle_transport_data(%__MODULE__{buffer: buffer} = state, data) when is_binary(data) do
    cond do
      data == <<>> ->
        rearm_or_close(state)

      state.machine.pending == nil ->
        {:noreply,
         fail_terminal(state, {:error, Error.new(:invalid_frame, :unexpected_unsolicited_data)})}

      true ->
        case Buffer.feed(buffer, data) do
          {:ok, [], next_buffer} ->
            rearm_or_close(%{state | buffer: next_buffer})

          {:ok, [payload], next_buffer} ->
            next_state = %{state | buffer: next_buffer}

            if next_buffer.data == <<>> do
              handle_single_length_payload(next_state, payload)
            else
              handle_trailing_length_payload(next_state, payload)
            end

          {:ok, [payload | _rest], next_buffer} ->
            handle_trailing_length_payload(%{state | buffer: next_buffer}, payload)

          {:error, [payload | _rest], _err} ->
            handle_trailing_length_payload(state, payload)

          {:error, [], err} ->
            {:noreply, fail_terminal(state, {:error, err})}
        end
    end
  end

  defp handle_transport_data(
         %__MODULE__{buffer: %Buffer{data: buf_data}, codec: codec} = state,
         frame
       ) do
    if buf_data == <<>> do
      case codec.decode(frame) do
        {:ok, msg} when is_map(msg) ->
          case step_and_execute(state, {:frame, msg}) do
            {:ok, next_state} ->
              rearm_or_close(next_state)

            {:closed, closed_state} ->
              {:noreply, closed_state}

            {:upgrade_tls, pair_record, upgrading_state} ->
              {:noreply, upgrading_state, {:continue, {:upgrade_tls, pair_record}}}
          end

        {:ok, _non_map} ->
          {:noreply,
           fail_terminal(state, {:error, Error.new(:invalid_frame, :expected_map_frame)})}

        {:error, err} ->
          {:noreply, fail_terminal(state, {:error, err})}
      end
    else
      {:noreply,
       fail_terminal(state, {:error, Error.new(:invalid_frame, :unexpected_non_binary_frame)})}
    end
  end

  defp handle_single_length_payload(state, payload) do
    case decode_length_payload(state, payload) do
      {:ok, msg} ->
        case step_and_execute(state, {:frame, msg}) do
          {:ok, next_state} ->
            rearm_or_close(next_state)

          {:closed, closed_state} ->
            {:noreply, closed_state}

          {:upgrade_tls, pair_record, upgrading_state} ->
            {:noreply, upgrading_state, {:continue, {:upgrade_tls, pair_record}}}
        end

      {:error, err} ->
        {:noreply, fail_terminal(state, {:error, err})}
    end
  end

  defp handle_trailing_length_payload(
         %__MODULE__{machine: %Lockdown{phase: :starting_session}} = state,
         payload
       ) do
    case decode_length_payload(state, payload) do
      {:ok, msg} ->
        if is_binary(Map.get(msg, "SessionID")) and Map.get(msg, "EnableSessionSSL") == true do
          {:noreply,
           fail_terminal(state, {:error, Error.new(:invalid_frame, :frame_during_tls_upgrade)})}
        else
          {:noreply,
           fail_terminal(state, {:error, Error.new(:invalid_frame, :unexpected_trailing_data)})}
        end

      {:error, err} ->
        {:noreply, fail_terminal(state, {:error, err})}
    end
  end

  defp handle_trailing_length_payload(state, _payload) do
    {:noreply,
     fail_terminal(state, {:error, Error.new(:invalid_frame, :unexpected_trailing_data)})}
  end

  defp decode_length_payload(
         %__MODULE__{buffer: %Buffer{max_frame_size: max}, codec: codec},
         payload
       ) do
    case LengthFrame.encode_raw(payload, max) do
      {:ok, binary_frame} ->
        case decode_binary_frame(codec, binary_frame, max) do
          {:ok, msg} when is_map(msg) ->
            {:ok, msg}

          {:ok, _non_map} ->
            {:error, Error.new(:invalid_frame, :expected_map_frame)}

          {:error, err} ->
            {:error, err}
        end

      {:error, err} ->
        {:error, err}
    end
  end

  defp decode_binary_frame(codec, binary_frame, max_frame_size) do
    if :erlang.function_exported(codec, :decode, 2) do
      codec.decode(binary_frame, max_frame_size)
    else
      codec.decode(binary_frame)
    end
  end

  # ---------------------------------------------------------------------------
  # Machine stepping & action execution
  # ---------------------------------------------------------------------------

  defp step_and_execute(%__MODULE__{machine: machine} = state, event) do
    {next_machine, actions} = Lockdown.step(machine, event)
    execute_actions(actions, %{state | machine: next_machine})
  end

  defp fail_terminal(%__MODULE__{machine: machine} = state, event) do
    {next_machine, actions} = Lockdown.step(machine, event)
    execute_terminal_actions(actions, %{state | machine: next_machine})
  end

  defp execute_actions([], state) do
    if state.machine.phase == :closed do
      {:closed, state}
    else
      {:ok, state}
    end
  end

  defp execute_actions([{:reply, from, result} | rest], state) do
    next_state = cancel_caller_timer(state, from)
    GenServer.reply(from, result)
    execute_actions(rest, next_state)
  end

  defp execute_actions([{:send, msg} | rest], state) do
    cond do
      state.machine.phase == :upgrading_tls ->
        {:closed,
         fail_terminal(state, {:error, Error.new(:invalid_state, :send_during_tls_upgrade)})}

      state.socket == nil ->
        {:closed, fail_terminal(state, :closed)}

      true ->
        case encode_and_send(state.codec, state.transport, state.socket, msg) do
          :ok ->
            execute_actions(rest, state)

          {:error, err} ->
            {:closed, fail_terminal(state, error_event(err))}
        end
    end
  end

  defp execute_actions([{:upgrade_tls, pair_record} | _rest], state) do
    {:upgrade_tls, pair_record, state}
  end

  defp execute_actions([:close | rest], state) do
    closed_state = close_socket(state)
    {:closed, execute_terminal_actions(rest, closed_state)}
  end

  defp execute_terminal_actions([], state), do: state

  defp execute_terminal_actions([{:reply, from, result} | rest], state) do
    next_state = cancel_caller_timer(state, from)
    GenServer.reply(from, result)
    execute_terminal_actions(rest, next_state)
  end

  defp execute_terminal_actions([:close | rest], state) do
    closed_state = close_socket(state)
    execute_terminal_actions(rest, closed_state)
  end

  defp execute_terminal_actions([_other | rest], state) do
    execute_terminal_actions(rest, state)
  end

  defp encode_and_send(codec, transport, sock, msg) do
    case codec.encode(msg) do
      {:ok, frame} ->
        case transport.send(sock, frame) do
          :ok -> :ok
          {:error, reason} -> {:error, transport_error(reason)}
        end

      {:error, err} ->
        {:error, err}
    end
  end

  defp close_socket(
         %__MODULE__{transport: transport, socket: sock, buffer: buffer, timers: timers} = state
       ) do
    cancel_all_timers(timers)

    if sock != nil do
      :ok = transport.close(sock)
    end

    %{state | socket: nil, buffer: %{buffer | data: <<>>}, timers: []}
  end

  defp maybe_arm_timer(state, _from, :infinity), do: state

  defp maybe_arm_timer(%__MODULE__{machine: machine, timers: timers} = state, from, timeout)
       when is_integer(timeout) and timeout >= 0 do
    if caller_waiting?(machine, from) do
      timer_ref = Process.send_after(self(), {:request_timeout, from}, timeout)
      %{state | timers: [{from, timer_ref} | timers]}
    else
      state
    end
  end

  defp caller_waiting?(%Lockdown{pending: {from, _req}}, from), do: true
  defp caller_waiting?(%Lockdown{queue: queue}, from), do: in_queue?(queue, from)

  defp in_queue?([], _from), do: false
  defp in_queue?([{from, _req} | _rest], from), do: true
  defp in_queue?([_other | rest], from), do: in_queue?(rest, from)

  defp cancel_caller_timer(%__MODULE__{timers: timers} = state, from) do
    case pop_timer(timers, from) do
      {:ok, timer_ref, remaining_timers} ->
        cancel_timer_ref(timer_ref)
        %{state | timers: remaining_timers}

      :error ->
        state
    end
  end

  defp cancel_all_timers([]), do: :ok

  defp cancel_all_timers([{_from, timer_ref} | rest]) do
    cancel_timer_ref(timer_ref)
    cancel_all_timers(rest)
  end

  defp reply_closed_to_waiters(%Lockdown{pending: pending, queue: queue}) do
    reply = {:error, Error.new(:closed)}

    case pending do
      {from, _req} -> GenServer.reply(from, reply)
      nil -> :ok
    end

    reply_closed_queue(queue, reply)
  end

  defp reply_closed_queue([], _reply), do: :ok

  defp reply_closed_queue([{from, _req} | rest], reply) do
    GenServer.reply(from, reply)
    reply_closed_queue(rest, reply)
  end

  defp take_tls_upgrade_budget(%__MODULE__{timers: timers} = state, from) do
    case pop_timer(timers, from) do
      :error ->
        {:ok, :infinity, nil, state}

      {:ok, timer_ref, remaining_timers} ->
        next_state = %{state | timers: remaining_timers}

        case cancel_timer_remaining(timer_ref) do
          remaining when is_integer(remaining) and remaining > 0 ->
            deadline_ref = Process.send_after(self(), {:request_timeout, from}, remaining)
            {:ok, remaining, deadline_ref, next_state}

          _expired ->
            {:expired, next_state}
        end
    end
  end

  defp run_tls_upgrade(state, transport, sock, pair_record, from, timeout, deadline_ref) do
    case upgrade_transport_tls(transport, sock, pair_record, timeout) do
      {:ok, tls_sock} ->
        upgraded_state = %{state | socket: tls_sock}

        if tls_deadline_expired?(deadline_ref) do
          {:noreply, fail_terminal(upgraded_state, {:timeout, from})}
        else
          complete_tls_upgrade(upgraded_state)
        end

      {:error, reason} ->
        cancel_timer_ref(deadline_ref)
        handle_tls_upgrade_error(state, from, timeout, reason)
    end
  end

  defp complete_tls_upgrade(upgraded_state) do
    case step_and_execute(upgraded_state, :tls_upgraded) do
      {:ok, next_state} ->
        rearm_or_close(next_state)

      {:closed, closed_state} ->
        {:noreply, closed_state}

      {:upgrade_tls, next_pair_record, next_state} ->
        {:noreply, next_state, {:continue, {:upgrade_tls, next_pair_record}}}
    end
  end

  defp upgrade_transport_tls(transport, sock, pair_record, timeout) do
    if :erlang.function_exported(transport, :upgrade_tls, 3) do
      transport.upgrade_tls(sock, pair_record, timeout)
    else
      transport.upgrade_tls(sock, pair_record)
    end
  end

  defp handle_tls_upgrade_error(state, from, timeout, reason) do
    if timeout != :infinity and tls_timeout_error?(reason) do
      {:noreply, fail_terminal(state, {:timeout, from})}
    else
      detail =
        case reason do
          %Error{reason: :tls_failed, detail: detail} -> detail
          other -> other
        end

      {:noreply, fail_terminal(state, {:tls_failed, detail})}
    end
  end

  defp tls_timeout_error?(:timeout), do: true
  defp tls_timeout_error?(%Error{reason: :timeout}), do: true
  defp tls_timeout_error?(%Error{reason: :tls_failed, detail: :timeout}), do: true
  defp tls_timeout_error?(_other), do: false

  # Catch-all clause is kept for Lean 4 totality in LockdownConnUnboundedProofs.lean.
  @dialyzer {:nowarn_function, tls_deadline_expired?: 1}
  defp tls_deadline_expired?(nil), do: false

  defp tls_deadline_expired?(timer_ref) when is_reference(timer_ref) do
    Process.cancel_timer(timer_ref) == false
  end

  defp tls_deadline_expired?(_other), do: true

  defp cancel_timer_remaining(timer_ref) when is_reference(timer_ref) do
    Process.cancel_timer(timer_ref)
  end

  defp cancel_timer_remaining(_other), do: false

  defp cancel_timer_ref(timer_ref) when is_reference(timer_ref) do
    _ = Process.cancel_timer(timer_ref, info: false)
    :ok
  end

  defp cancel_timer_ref(_other), do: :ok

  defp pop_timer([], _from), do: :error
  defp pop_timer([{from, timer_ref} | rest], from), do: {:ok, timer_ref, rest}

  defp pop_timer([entry | rest], from) do
    case pop_timer(rest, from) do
      {:ok, timer_ref, next_rest} -> {:ok, timer_ref, [entry | next_rest]}
      :error -> :error
    end
  end

  defp valid_timeout?(:infinity), do: true
  defp valid_timeout?(timeout) when is_integer(timeout) and timeout >= 0, do: true
  defp valid_timeout?(_other), do: false

  defp protocol_request?(:query_type), do: true
  defp protocol_request?({:get_value, _domain, _key}), do: true
  defp protocol_request?({:pair, _pair_record}), do: true
  defp protocol_request?({:validate_pair, _pair_record}), do: true
  defp protocol_request?({:unpair, _pair_record}), do: true
  defp protocol_request?({:start_session, _host_id, _system_buid, _pair_record}), do: true
  defp protocol_request?({:start_service, _service_name}), do: true
  defp protocol_request?(:stop_session), do: true
  defp protocol_request?(_other), do: false

  defp transport_error(:closed), do: Error.new(:closed)
  defp transport_error(%Error{} = err), do: err
  defp transport_error(reason), do: Error.new(:transport_error, reason)

  defp error_event(%Error{reason: :closed}), do: :closed
  defp error_event(%Error{} = err), do: {:error, err}

  defp get_opt([], _key, default), do: default
  defp get_opt([{key, val} | _rest], key, _default), do: val
  defp get_opt([_other | rest], key, default), do: get_opt(rest, key, default)
end
