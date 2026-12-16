defmodule Cordial.Server.Syslog do
  @moduledoc """
  Layer 2 `GenServer` driving `Cordial.Machine.Syslog` over an injected
  `Cordial.Transport` for `com.apple.syslog_relay`.

  Configured with `restart: :temporary` (intended to run unlinked from the
  consumer under a `DynamicSupervisor`) and monitors the `into` consumer PID via
  `Process.monitor/1`. Delivers `{tag, {:syslog, entry}}`, `{tag, :passive}`,
  `{tag, :closed}`, and `{tag, {:error, %Cordial.Error{}}}` messages to `into`,
  arming the underlying transport with `active: :once` strictly on `:pull_socket`
  actions emitted by `Cordial.Machine.Syslog`.

  If `into` exits (`:DOWN`), the worker closes the transport immediately and
  shuts down cleanly.
  """

  use GenServer, restart: :temporary

  alias Cordial.Error
  alias Cordial.Machine.Syslog, as: Machine

  @default_max_frame_size 1024 * 1024

  @type t :: %__MODULE__{
          transport: module(),
          socket: Cordial.Transport.socket() | nil,
          into: pid() | nil,
          into_mon: reference() | nil,
          opener: pid() | nil,
          opener_mon: reference() | nil,
          tag: term(),
          pending_msgs: [term()],
          machine: Machine.t()
        }

  defstruct [
    :transport,
    :socket,
    :into,
    :into_mon,
    :opener,
    :opener_mon,
    :tag,
    pending_msgs: [],
    machine: %Machine{}
  ]

  # ---------------------------------------------------------------------------
  # Client API
  # ---------------------------------------------------------------------------

  @doc """
  Starts a `Cordial.Server.Syslog` process.

  ## Options

    * `:transport` (required) — module implementing `Cordial.Transport`.
    * `:into` (optional when `:endpoint` is `nil`; required `pid()` when
      `:endpoint` is provided) — consumer PID receiving syslog notifications
      and monitored via `Process.monitor/1`. When omitted on an unconnected
      server, `connect/3` or `attach/3` binds and monitors the caller PID.
    * `:opener` (optional, default `nil`) — temporary setup caller PID
      monitored via `Process.monitor/1` while the server is unattached
      (`socket == nil`). If `:opener` exits before `connect/3` or `attach/3`
      completes, the worker stops cleanly without notifying `:into`.
      Demonitored as soon as `connect/3` or `attach/3` begins (and ignored when
      `:endpoint` is provided or when `:opener` equals `:into`).
    * `:tag` (optional, default `:syslog`) — tag wrapped around delivered
      messages (`{tag, event}`).
    * `:active` (optional, default `:once`) — initial flow-control mode:
      `true | false | :once | non_neg_integer()`.
    * `:max_frame_size` (optional, default `1_048_576`) — maximum NUL-delimited
      entry size in bytes for `Cordial.Wire.Buffer`.
    * `:endpoint` (optional, default `nil`) — transport endpoint to connect to
      immediately during `init/1`. For an already-connected socket, ensure the
      socket is passive (`active: false`) with any already-received data
      accounted for, start without `:endpoint`, transfer ownership via
      `transport.controlling_process(sock, pid)`, and call `attach/3`.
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
  Connects an unconnected `Server.Syslog` worker to `endpoint` and initializes
  flow control according to its configured `:active` mode.
  """
  @spec connect(GenServer.server(), Cordial.Transport.endpoint(), timeout()) ::
          :ok | {:error, Error.t()}
  def connect(server, endpoint, timeout \\ 5_000) do
    call_server(server, {:connect, endpoint}, timeout)
  end

  @doc """
  Attaches an already-connected, passive (`active: false`) `socket` whose
  ownership has already been transferred to `server` via
  `transport.controlling_process/2`, and initializes flow control according to
  the worker's configured `:active` mode.

  The caller must ensure `socket` is passive and any previously received bytes
  are drained before calling `controlling_process/2`. Non-terminal messages
  arriving before `attach/3` executes are ignored once attached, while matching
  terminal transport events (`:closed` or `{:error, reason}`) delivered during
  handoff are preserved and processed immediately on `attach/3`.
  """
  @spec attach(GenServer.server(), Cordial.Transport.socket(), timeout()) ::
          :ok | {:error, Error.t()}
  def attach(server, socket, timeout \\ 5_000) do
    call_server(server, {:attach, socket}, timeout)
  end

  @doc """
  Updates flow-control options on the syslog worker (`active: true | false | :once | non_neg_integer()`).

  Positive integer updates (`active: n` with `n > 0`) add `n` to any remaining
  integer credit, or set credit to `n` when transitioning from `false`, `true`,
  or `:once` (matching `:inet.setopts/2`). Setting `active: 0` immediately
  transitions to passive (`false`) and delivers `{tag, :passive}`.
  """
  @spec setopts(GenServer.server(), keyword(), timeout()) :: :ok | {:error, Error.t()}
  def setopts(server, opts, timeout \\ 5_000) when is_list(opts) do
    call_server(server, {:setopts, opts}, timeout)
  end

  @doc """
  Stops the `Server.Syslog` worker cleanly, closing the transport socket and
  notifying `into` with `{tag, :closed}` if the stream is still open.

  Idempotent if the worker has already stopped.
  """
  @spec stop(GenServer.server(), timeout()) :: :ok
  def stop(server, timeout \\ 5_000) do
    try do
      GenServer.stop(server, :normal, timeout)
    catch
      :exit, {:noproc, _} -> :ok
      :exit, {:normal, _} -> :ok
      :exit, {:shutdown, _} -> :ok
      :exit, {{:shutdown, _}, _} -> :ok
    end
  end

  defp call_server(server, request, timeout) do
    try do
      GenServer.call(server, request, timeout)
    catch
      :exit, {:noproc, _} -> {:error, Error.new(:closed)}
      :exit, {:normal, _} -> {:error, Error.new(:closed)}
      :exit, {:shutdown, _} -> {:error, Error.new(:closed)}
      :exit, {{:shutdown, _}, _} -> {:error, Error.new(:closed)}
      :exit, {:timeout, _} -> {:error, Error.new(:timeout)}
    end
  end

  # ---------------------------------------------------------------------------
  # GenServer callbacks
  # ---------------------------------------------------------------------------

  @impl GenServer
  def init(opts) when is_list(opts) do
    transport = get_opt(opts, :transport, nil)
    into = get_opt(opts, :into, nil)
    opener = get_opt(opts, :opener, nil)
    tag = get_opt(opts, :tag, :syslog)
    active = get_opt(opts, :active, :once)
    endpoint = get_opt(opts, :endpoint, nil)
    max_frame_size = get_opt(opts, :max_frame_size, @default_max_frame_size)

    cond do
      not is_atom(transport) or transport == nil ->
        {:stop, Error.new(:invalid_option, {:transport, transport})}

      into != nil and not is_pid(into) ->
        {:stop, Error.new(:invalid_option, {:into, into})}

      opener != nil and not is_pid(opener) ->
        {:stop, Error.new(:invalid_option, {:opener, opener})}

      endpoint != nil and into == nil ->
        {:stop, Error.new(:invalid_option, {:into, nil})}

      not valid_active?(active) ->
        {:stop, Error.new(:invalid_option, {:active, active})}

      not is_integer(max_frame_size) or max_frame_size < 0 ->
        {:stop, Error.new(:invalid_option, {:max_frame_size, max_frame_size})}

      true ->
        Process.flag(:trap_exit, true)
        into_mon = if into != nil, do: Process.monitor(into), else: nil

        {monitored_opener, opener_mon} =
          if endpoint == nil and opener != nil and opener != into do
            {opener, Process.monitor(opener)}
          else
            {nil, nil}
          end

        state = %__MODULE__{
          transport: transport,
          socket: nil,
          into: into,
          into_mon: into_mon,
          opener: monitored_opener,
          opener_mon: opener_mon,
          tag: tag,
          pending_msgs: [],
          machine: Machine.new(active, max_frame_size)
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
        {caller_pid, _ref},
        %__MODULE__{socket: nil, machine: %Machine{phase: :open}} = state
      ) do
    case release_opener(%{state | pending_msgs: []}) do
      {:opener_down, cleared_state} ->
        {:stop, :normal, {:error, Error.new(:closed)}, close_silently(cleared_state)}

      {:ok, cleared_state} ->
        bound_state = ensure_consumer_monitored(cleared_state, caller_pid)

        case open_connection(bound_state, endpoint) do
          {:ok, next_state} ->
            {:reply, :ok, next_state}

          {:error, err, closed_state} ->
            {:stop, :normal, {:error, err}, closed_state}
        end
    end
  end

  def handle_call(
        {:connect, _endpoint},
        _from,
        %__MODULE__{machine: %Machine{phase: :closed}} = state
      ) do
    {:reply, {:error, Error.new(:closed)}, state}
  end

  def handle_call(
        {:connect, _endpoint},
        _from,
        %__MODULE__{machine: %Machine{phase: phase}} = state
      ) do
    {:reply, {:error, Error.new(:invalid_state, phase)}, state}
  end

  def handle_call(
        {:attach, nil},
        _from,
        %__MODULE__{socket: nil, machine: %Machine{phase: :open}} = state
      ) do
    {:reply, {:error, Error.new(:invalid_option, {:socket, nil})}, state}
  end

  def handle_call(
        {:attach, sock},
        {caller_pid, _ref},
        %__MODULE__{
          transport: transport,
          socket: nil,
          machine: %Machine{phase: :open},
          pending_msgs: pending
        } = state
      ) do
    case release_opener(%{state | pending_msgs: []}) do
      {:opener_down, cleared_state} ->
        {:stop, :normal, {:error, Error.new(:closed)},
         close_silently(%{cleared_state | socket: sock})}

      {:ok, cleared_state} ->
        bound_state = ensure_consumer_monitored(cleared_state, caller_pid)

        case find_pending_terminal(:lists.reverse(pending), transport, sock) do
          :none ->
            case activate_socket(bound_state, sock) do
              {:ok, next_state} ->
                {:reply, :ok, next_state}

              {:error, err, closed_state} ->
                {:stop, :normal, {:error, err}, closed_state}
            end

          :closed ->
            {:stop, :normal, :ok, close_with_closed(%{bound_state | socket: sock})}

          {:error, err} ->
            {:stop, :normal, :ok, close_with_error(%{bound_state | socket: sock}, err)}
        end
    end
  end

  def handle_call({:attach, _sock}, _from, %__MODULE__{machine: %Machine{phase: :closed}} = state) do
    {:reply, {:error, Error.new(:closed)}, state}
  end

  def handle_call({:attach, _sock}, _from, %__MODULE__{machine: %Machine{phase: phase}} = state) do
    {:reply, {:error, Error.new(:invalid_state, phase)}, state}
  end

  def handle_call(
        {:setopts, _opts},
        _from,
        %__MODULE__{machine: %Machine{phase: :closed}} = state
      ) do
    {:reply, {:error, Error.new(:closed)}, state}
  end

  def handle_call({:setopts, _opts}, _from, %__MODULE__{socket: nil} = state) do
    {:reply, {:error, Error.new(:invalid_state, :not_connected)}, state}
  end

  def handle_call({:setopts, opts}, _from, %__MODULE__{machine: machine} = state) do
    case parse_setopts(opts, :none) do
      {:ok, :none} ->
        {:reply, :ok, state}

      {:ok, {:set, mode}} ->
        case Machine.set_active(machine, mode) do
          {:ok, next_machine, actions} ->
            case execute_actions(actions, %{state | machine: next_machine}) do
              {:ok, updated_state} ->
                {:reply, :ok, updated_state}

              {:stop_error, err, closed_state} ->
                {:stop, :normal, {:error, err}, closed_state}
            end

          {:error, err} ->
            {:reply, {:error, err}, state}
        end

      {:error, err} ->
        {:reply, {:error, err}, state}
    end
  end

  def handle_call(request, _from, state) do
    {:reply, {:error, Error.new(:invalid_request, request)}, state}
  end

  @impl GenServer
  def handle_info(
        {:DOWN, mon_ref, :process, pid, _reason},
        %__MODULE__{into: pid, into_mon: mon_ref} = state
      )
      when mon_ref != nil do
    {:stop, :normal, close_on_consumer_down(state)}
  end

  def handle_info(
        {:DOWN, mon_ref, :process, pid, _reason},
        %__MODULE__{socket: nil, opener: pid, opener_mon: mon_ref} = state
      )
      when mon_ref != nil do
    {:stop, :normal, close_silently(%{state | opener: nil, opener_mon: nil})}
  end

  def handle_info(
        msg,
        %__MODULE__{socket: nil, machine: %Machine{phase: :open}, pending_msgs: pending} = state
      ) do
    {:noreply, %{state | pending_msgs: [msg | pending]}}
  end

  def handle_info(_msg, %__MODULE__{socket: nil} = state) do
    {:noreply, state}
  end

  def handle_info(msg, %__MODULE__{transport: transport, socket: sock} = state) do
    case transport.handle_msg(msg, sock) do
      {:data, chunk} when is_binary(chunk) ->
        step_and_handle(state, {:data, chunk})

      {:data, _non_binary} ->
        {:stop, :normal,
         close_with_error(state, Error.new(:invalid_frame, :expected_binary_data))}

      :closed ->
        step_and_handle(state, :closed)

      {:error, :closed} ->
        step_and_handle(state, :closed)

      {:error, %Error{reason: :closed}} ->
        step_and_handle(state, :closed)

      {:error, %Error{} = err} ->
        {:stop, :normal, close_with_error(state, err)}

      {:error, reason} ->
        step_and_handle(state, {:error, reason})

      :ignore ->
        {:noreply, state}
    end
  end

  @impl GenServer
  def terminate(
        _reason,
        %__MODULE__{
          transport: transport,
          socket: sock,
          into: into,
          into_mon: into_mon,
          opener_mon: opener_mon,
          tag: tag,
          machine: %Machine{phase: phase}
        }
      ) do
    if into_mon != nil do
      Process.demonitor(into_mon, [:flush])
    end

    if opener_mon != nil do
      Process.demonitor(opener_mon, [:flush])
    end

    if sock != nil do
      :ok = transport.close(sock)

      if phase == :open and into != nil do
        Kernel.send(into, {tag, :closed})
      end
    end

    :ok
  end

  # ---------------------------------------------------------------------------
  # Connection setup & machine action execution
  # ---------------------------------------------------------------------------

  defp ensure_consumer_monitored(%__MODULE__{into: nil} = state, caller_pid)
       when is_pid(caller_pid) do
    mon_ref = Process.monitor(caller_pid)
    %{state | into: caller_pid, into_mon: mon_ref}
  end

  defp ensure_consumer_monitored(state, _caller_pid), do: state

  defp open_connection(%__MODULE__{transport: transport} = state, endpoint) do
    case transport.connect(endpoint) do
      {:ok, sock} ->
        activate_socket(state, sock)

      {:error, reason} ->
        err = transport_error(reason)
        {:error, err, close_silently(state)}
    end
  end

  defp activate_socket(%__MODULE__{transport: transport, machine: machine} = state, sock) do
    {next_machine, actions} = Machine.init(machine)
    next_state = %{state | socket: sock, machine: next_machine}

    case execute_init_actions(actions, transport, sock) do
      :ok ->
        {:ok, next_state}

      {:error, err} ->
        :ok = transport.close(sock)
        {:error, err, close_silently(%{next_state | socket: nil})}
    end
  end

  defp find_pending_terminal([], _transport, _sock), do: :none

  defp find_pending_terminal([msg | rest], transport, sock) do
    case transport.handle_msg(msg, sock) do
      :closed ->
        :closed

      {:error, :closed} ->
        :closed

      {:error, %Error{reason: :closed}} ->
        :closed

      {:error, %Error{} = err} ->
        {:error, err}

      {:error, reason} ->
        {:error, Error.new(:transport_error, reason)}

      _non_terminal ->
        find_pending_terminal(rest, transport, sock)
    end
  end

  defp execute_init_actions([], _transport, _sock), do: :ok

  defp execute_init_actions([:pull_socket | rest], transport, sock) do
    case arm_socket(transport, sock) do
      :ok -> execute_init_actions(rest, transport, sock)
      {:error, err} -> {:error, err}
    end
  end

  defp step_and_handle(%__MODULE__{machine: machine} = state, event) do
    {next_machine, actions} = Machine.step(machine, event)

    case execute_actions(actions, %{state | machine: next_machine}) do
      {:ok, updated_state} ->
        if updated_state.machine.phase == :closed do
          {:stop, :normal, demonitor_consumer(updated_state)}
        else
          {:noreply, updated_state}
        end

      {:stop_error, _err, closed_state} ->
        {:stop, :normal, closed_state}
    end
  end

  defp execute_actions([], state), do: {:ok, state}

  defp execute_actions([{:deliver, entry} | rest], %__MODULE__{into: into, tag: tag} = state) do
    if into != nil do
      Kernel.send(into, {tag, {:syslog, entry}})
    end

    execute_actions(rest, state)
  end

  defp execute_actions([:notify_passive | rest], %__MODULE__{into: into, tag: tag} = state) do
    if into != nil do
      Kernel.send(into, {tag, :passive})
    end

    execute_actions(rest, state)
  end

  defp execute_actions([:pull_socket | _rest], %__MODULE__{socket: nil} = state) do
    closed_state = close_with_closed(state)
    {:stop_error, Error.new(:closed), closed_state}
  end

  defp execute_actions(
         [:pull_socket | rest],
         %__MODULE__{transport: transport, socket: sock} = state
       ) do
    case arm_socket(transport, sock) do
      :ok ->
        execute_actions(rest, state)

      {:error, %Error{reason: :closed} = err} ->
        {:stop_error, err, close_with_closed(state)}

      {:error, %Error{} = err} ->
        {:stop_error, err, close_with_error(state, err)}
    end
  end

  defp execute_actions([:notify_closed | rest], %__MODULE__{into: into, tag: tag} = state) do
    if into != nil do
      Kernel.send(into, {tag, :closed})
    end

    execute_actions(rest, state)
  end

  defp execute_actions(
         [{:notify_error, err} | rest],
         %__MODULE__{into: into, tag: tag} = state
       ) do
    if into != nil do
      Kernel.send(into, {tag, {:error, err}})
    end

    execute_actions(rest, state)
  end

  defp execute_actions([:close | rest], state) do
    closed_state = close_socket(state)
    execute_actions(rest, closed_state)
  end

  defp close_with_closed(%__MODULE__{machine: machine} = state) do
    {closed_machine, actions} = Machine.step(machine, :closed)
    {:ok, closed_state} = execute_terminal_actions(actions, %{state | machine: closed_machine})
    demonitor_consumer(closed_state)
  end

  defp close_with_error(%__MODULE__{machine: machine, into: into, tag: tag} = state, err) do
    closed_machine = %{machine | phase: :closed, socket_armed?: false, queue: []}

    if into != nil do
      Kernel.send(into, {tag, {:error, err}})
    end

    %{state | machine: closed_machine}
    |> close_socket()
    |> demonitor_consumer()
  end

  defp close_on_consumer_down(%__MODULE__{machine: machine} = state) do
    closed_machine = %{machine | phase: :closed, socket_armed?: false, queue: []}

    %{state | machine: closed_machine, into_mon: nil, pending_msgs: []}
    |> close_socket()
    |> demonitor_opener()
  end

  defp close_silently(%__MODULE__{machine: machine} = state) do
    closed_machine = %{machine | phase: :closed, socket_armed?: false, queue: []}

    %{state | machine: closed_machine, pending_msgs: []}
    |> close_socket()
    |> demonitor_consumer()
    |> demonitor_opener()
  end

  defp execute_terminal_actions([], state), do: {:ok, state}

  defp execute_terminal_actions(
         [:notify_closed | rest],
         %__MODULE__{into: into, tag: tag} = state
       ) do
    if into != nil do
      Kernel.send(into, {tag, :closed})
    end

    execute_terminal_actions(rest, state)
  end

  defp execute_terminal_actions(
         [{:notify_error, err} | rest],
         %__MODULE__{into: into, tag: tag} = state
       ) do
    if into != nil do
      Kernel.send(into, {tag, {:error, err}})
    end

    execute_terminal_actions(rest, state)
  end

  defp execute_terminal_actions([:close | rest], state) do
    execute_terminal_actions(rest, close_socket(state))
  end

  defp execute_terminal_actions([_other | rest], state) do
    execute_terminal_actions(rest, state)
  end

  defp arm_socket(transport, sock) do
    case transport.setopts(sock, active: :once) do
      :ok -> :ok
      {:error, reason} -> {:error, transport_error(reason)}
    end
  end

  defp close_socket(%__MODULE__{socket: nil} = state), do: state

  defp close_socket(%__MODULE__{transport: transport, socket: sock} = state) do
    :ok = transport.close(sock)
    %{state | socket: nil}
  end

  defp demonitor_consumer(%__MODULE__{into_mon: nil} = state), do: state

  defp demonitor_consumer(%__MODULE__{into_mon: mon_ref} = state) do
    Process.demonitor(mon_ref, [:flush])
    %{state | into_mon: nil}
  end

  defp demonitor_opener(%__MODULE__{opener_mon: nil} = state), do: state

  defp demonitor_opener(%__MODULE__{opener_mon: mon_ref} = state) do
    Process.demonitor(mon_ref, [:flush])
    %{state | opener: nil, opener_mon: nil}
  end

  defp release_opener(%__MODULE__{opener_mon: nil} = state), do: {:ok, state}

  defp release_opener(%__MODULE__{opener_mon: mon_ref} = state) do
    cleared = %{state | opener: nil, opener_mon: nil}

    if Process.demonitor(mon_ref, [:flush, :info]) do
      {:ok, cleared}
    else
      {:opener_down, cleared}
    end
  end

  # ---------------------------------------------------------------------------
  # Option & error helpers (plain recursion; no Enum/protocol dispatch)
  # ---------------------------------------------------------------------------

  defp parse_setopts([], mode), do: {:ok, mode}

  defp parse_setopts([{:active, mode} | rest], _prev) do
    if valid_active?(mode) do
      parse_setopts(rest, {:set, mode})
    else
      {:error, Error.new(:invalid_option, {:active, mode})}
    end
  end

  defp parse_setopts([opt | _rest], _prev) do
    {:error, Error.new(:invalid_option, opt)}
  end

  defp parse_setopts(invalid, _prev) do
    {:error, Error.new(:invalid_option, invalid)}
  end

  defp valid_active?(true), do: true
  defp valid_active?(false), do: true
  defp valid_active?(:once), do: true
  defp valid_active?(n) when is_integer(n) and n >= 0, do: true
  defp valid_active?(_other), do: false

  defp transport_error(:closed), do: Error.new(:closed)
  defp transport_error(%Error{} = err), do: err
  defp transport_error(reason), do: Error.new(:transport_error, reason)

  defp get_opt([], _key, default), do: default
  defp get_opt([{key, val} | _rest], key, _default), do: val
  defp get_opt([_other | rest], key, default), do: get_opt(rest, key, default)
end
