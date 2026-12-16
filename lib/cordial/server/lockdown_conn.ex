defmodule Cordial.Server.LockdownConn do
  @moduledoc """
  Layer 2 `GenServer` driving `Cordial.Machine.Lockdown` over an injected
  `Cordial.Transport` and `Cordial.Codec`, backed by `Cordial.Wire.Buffer`
  (`:length` framing) for binary wire transports.

  Translates client calls (`query_type`, `get_value`, `pair`, `validate_pair`,
  `unpair`, `start_session`, `start_service`, `stop_session`), incoming
  transport frames, TLS upgrades, and disconnect/error events through
  `Cordial.Machine.Lockdown.step/2`, keeping `pair_record` completely opaque.
  """

  use GenServer

  alias Cordial.Error
  alias Cordial.Machine.Lockdown
  alias Cordial.Wire.{Buffer, LengthFrame}

  @default_max_frame_size 16 * 1024 * 1024

  @type t :: %__MODULE__{
          transport: module(),
          codec: module(),
          socket: Cordial.Transport.socket() | nil,
          buffer: Buffer.t(),
          machine: Lockdown.t()
        }

  defstruct [
    :transport,
    :codec,
    :socket,
    :buffer,
    machine: %Lockdown{}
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
      immediately during `init/1`. Mutually exclusive with `:socket`.
    * `:socket` (optional, default `nil`) — already-connected transport socket
      to arm immediately during `init/1`. Mutually exclusive with `:endpoint`.
    * `:max_frame_size` (optional) — maximum `:length` payload size in bytes
      for `Cordial.Wire.Buffer`.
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
    GenServer.call(server, :query_type, timeout)
  end

  @doc """
  Sends a `GetValue` request with optional `:domain` and `:key` options.
  """
  @spec get_value(GenServer.server(), keyword(), timeout()) ::
          {:ok, term()} | {:error, Error.t()}
  def get_value(server, opts \\ [], timeout \\ 5_000) when is_list(opts) do
    domain = get_opt(opts, :domain, nil)
    key = get_opt(opts, :key, nil)
    GenServer.call(server, {:get_value, domain, key}, timeout)
  end

  @doc """
  Sends a `Pair` request with an opaque `pair_record`.
  """
  @spec pair(GenServer.server(), term(), timeout()) :: {:ok, map()} | {:error, Error.t()}
  def pair(server, pair_record, timeout \\ 5_000) do
    GenServer.call(server, {:pair, pair_record}, timeout)
  end

  @doc """
  Sends a `ValidatePair` request with an opaque `pair_record`.
  """
  @spec validate_pair(GenServer.server(), term(), timeout()) :: :ok | {:error, Error.t()}
  def validate_pair(server, pair_record, timeout \\ 5_000) do
    GenServer.call(server, {:validate_pair, pair_record}, timeout)
  end

  @doc """
  Sends an `Unpair` request with an opaque `pair_record`.
  """
  @spec unpair(GenServer.server(), term(), timeout()) :: :ok | {:error, Error.t()}
  def unpair(server, pair_record, timeout \\ 5_000) do
    GenServer.call(server, {:unpair, pair_record}, timeout)
  end

  @doc """
  Sends a `StartSession` request with `host_id`, `system_buid`, and an opaque
  `pair_record` used if `lockdownd` requests a mid-stream TLS upgrade.
  """
  @spec start_session(GenServer.server(), String.t(), String.t(), term(), timeout()) ::
          :ok | {:error, Error.t()}
  def start_session(server, host_id, system_buid, pair_record, timeout \\ 5_000) do
    GenServer.call(server, {:start_session, host_id, system_buid, pair_record}, timeout)
  end

  @doc """
  Sends a `StartService` request for `service_name`. Requires an active session.
  """
  @spec start_service(GenServer.server(), String.t(), timeout()) ::
          {:ok, %{port: :inet.port_number(), ssl?: boolean()}} | {:error, Error.t()}
  def start_service(server, service_name, timeout \\ 5_000) do
    GenServer.call(server, {:start_service, service_name}, timeout)
  end

  @doc """
  Sends a `StopSession` request for the active session.
  """
  @spec stop_session(GenServer.server(), timeout()) :: :ok | {:error, Error.t()}
  def stop_session(server, timeout \\ 5_000) do
    GenServer.call(server, :stop_session, timeout)
  end

  @doc """
  Stops the `LockdownConn` process cleanly, closing its transport socket if open.
  """
  @spec stop(GenServer.server(), timeout()) :: :ok
  def stop(server, timeout \\ 5_000) do
    GenServer.stop(server, :normal, timeout)
  end

  # ---------------------------------------------------------------------------
  # GenServer callbacks
  # ---------------------------------------------------------------------------

  @impl GenServer
  def init(opts) when is_list(opts) do
    transport = get_opt(opts, :transport, nil)
    codec = get_opt(opts, :codec, Cordial.Codec.Length)
    endpoint = get_opt(opts, :endpoint, nil)
    socket = get_opt(opts, :socket, nil)
    max_frame_size = get_opt(opts, :max_frame_size, @default_max_frame_size)

    cond do
      not is_atom(transport) or transport == nil ->
        {:stop, Error.new(:invalid_option, {:transport, transport})}

      not is_atom(codec) or codec == nil ->
        {:stop, Error.new(:invalid_option, {:codec, codec})}

      not is_integer(max_frame_size) or max_frame_size < 0 ->
        {:stop, Error.new(:invalid_option, {:max_frame_size, max_frame_size})}

      endpoint != nil and socket != nil ->
        {:stop, Error.new(:invalid_option, {:endpoint_and_socket, {endpoint, socket}})}

      true ->
        state = %__MODULE__{
          transport: transport,
          codec: codec,
          socket: nil,
          buffer: Buffer.new(:length, max_frame_size),
          machine: Lockdown.new()
        }

        cond do
          endpoint != nil ->
            case open_connection(state, endpoint) do
              {:ok, next_state} -> {:ok, next_state}
              {:error, err, _closed_state} -> {:stop, err}
            end

          socket != nil ->
            case attach_socket(state, socket) do
              {:ok, next_state} -> {:ok, next_state}
              {:error, err, _closed_state} -> {:stop, err}
            end

          true ->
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

  def handle_call(request, from, %__MODULE__{machine: %Lockdown{phase: :closed}} = state) do
    if protocol_request?(request) do
      case step_and_execute(state, {:call, from, request}) do
        {:ok, next_state} ->
          {:noreply, next_state}

        {:closed, next_state} ->
          {:noreply, next_state}

        {:upgrade_tls, pair_record, next_state} ->
          {:noreply, next_state, {:continue, {:upgrade_tls, pair_record}}}
      end
    else
      {:reply, {:error, Error.new(:invalid_request, request)}, state}
    end
  end

  def handle_call(request, _from, %__MODULE__{socket: nil} = state) do
    if protocol_request?(request) do
      {:reply, {:error, Error.new(:invalid_state, :not_connected)}, state}
    else
      {:reply, {:error, Error.new(:invalid_request, request)}, state}
    end
  end

  def handle_call(request, from, state) do
    if protocol_request?(request) do
      case step_and_execute(state, {:call, from, request}) do
        {:ok, next_state} ->
          {:noreply, next_state}

        {:closed, next_state} ->
          {:noreply, next_state}

        {:upgrade_tls, pair_record, next_state} ->
          {:noreply, next_state, {:continue, {:upgrade_tls, pair_record}}}
      end
    else
      {:reply, {:error, Error.new(:invalid_request, request)}, state}
    end
  end

  @impl GenServer
  def handle_continue(
        {:upgrade_tls, pair_record},
        %__MODULE__{socket: sock, transport: transport, machine: %Lockdown{phase: :upgrading_tls}} =
          state
      )
      when sock != nil do
    case transport.upgrade_tls(sock, pair_record) do
      {:ok, tls_sock} ->
        upgraded_state = %{state | socket: tls_sock}

        case step_and_execute(upgraded_state, :tls_upgraded) do
          {:ok, next_state} ->
            rearm_or_close(next_state)

          {:closed, closed_state} ->
            {:noreply, closed_state}

          {:upgrade_tls, next_pair_record, next_state} ->
            {:noreply, next_state, {:continue, {:upgrade_tls, next_pair_record}}}
        end

      {:error, reason} ->
        {:noreply, fail_terminal(state, {:tls_failed, reason})}
    end
  end

  def handle_continue(_other, state) do
    {:noreply, state}
  end

  @impl GenServer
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
  def terminate(_reason, %__MODULE__{socket: nil}), do: :ok

  def terminate(_reason, %__MODULE__{transport: transport, socket: sock}) do
    :ok = transport.close(sock)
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
    case Buffer.feed(buffer, data) do
      {:ok, raw_payloads, next_buffer} ->
        process_raw_payloads(raw_payloads, %{state | buffer: next_buffer})

      {:error, err} ->
        {:noreply, fail_terminal(state, {:error, err})}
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

  defp process_raw_payloads([], state) do
    rearm_or_close(state)
  end

  defp process_raw_payloads([payload | rest], state) do
    case decode_length_payload(state, payload) do
      {:ok, msg} ->
        case step_and_execute(state, {:frame, msg}) do
          {:ok, next_state} ->
            process_raw_payloads(rest, next_state)

          {:closed, closed_state} ->
            {:noreply, closed_state}

          {:upgrade_tls, pair_record, upgrading_state} ->
            if rest == [] and upgrading_state.buffer.data == <<>> do
              {:noreply, upgrading_state, {:continue, {:upgrade_tls, pair_record}}}
            else
              {:noreply, fail_terminal(upgrading_state, {:frame, :trailing_plaintext})}
            end
        end

      {:error, err} ->
        {:noreply, fail_terminal(state, {:error, err})}
    end
  end

  defp decode_length_payload(
         %__MODULE__{buffer: %Buffer{max_frame_size: max}, codec: codec},
         payload
       ) do
    case LengthFrame.encode_raw(payload, max) do
      {:ok, binary_frame} ->
        case codec.decode(binary_frame) do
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
    GenServer.reply(from, result)
    execute_actions(rest, state)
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
    GenServer.reply(from, result)
    execute_terminal_actions(rest, state)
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

  defp close_socket(%__MODULE__{transport: transport, socket: sock, buffer: buffer} = state) do
    if sock != nil do
      :ok = transport.close(sock)
    end

    %{state | socket: nil, buffer: %{buffer | data: <<>>}}
  end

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
