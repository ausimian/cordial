defmodule Cordial.Test.FakeTransport do
  @moduledoc """
  In-memory `Cordial.Transport` implementation over pure BEAM messaging for
  ExUnit tests and Lynx `server_law` verification.

  A `FakeTransport` endpoint is a `GenServer` that holds connection state
  (`active` delivery mode, passive receive buffers, outbound frames, TLS upgrade
  state, and peer lifecycle) without sockets, ports, or named process
  registries. Callers register its `Cordial.Transport` callbacks via
  `dynamic &Cordial.Test.FakeTransport.*/...` in Lynx `server_law`s and pass
  the endpoint PID as the `connect/2` target.

  The `timeout` arguments of `connect/2`, `send/3`, and `upgrade_tls/3` are
  ignored; only `recv/3` honors its timeout.
  """

  @behaviour Cordial.Transport

  use GenServer

  alias Cordial.Test.FakeTransport.Socket

  @type socket :: Socket.t()
  @type endpoint :: pid()

  # ---------------------------------------------------------------------------
  # Endpoint lifecycle & peer/test control API
  # ---------------------------------------------------------------------------

  @doc """
  Starts a `FakeTransport` endpoint `GenServer`.

  ## Options

    * `:connect_result` — `:ok` (default) or `{:error, reason}` returned by
      `connect/2`.
    * `:tls_result` — `:ok` (default) or `{:error, reason}` returned by
      `upgrade_tls/3`.
    * `:single_connection` — when `true`, only the first `connect/2` opens a
      connection. A later `connect/2` is held until the first `setopts/2` call
      (successful or not), then returns `{:error, :already_connected}`, so
      racing openers learn that another opener has finished attaching.
    * `:notify` — optional `pid()` notified on transport activity
      (`{:fake_transport_connected, id}`, `{:fake_transport_sent, id, payload}`,
      `{:fake_transport_tls_upgraded, id, credentials}`,
      `{:fake_transport_closed, id}`).
  """
  @spec start_link(keyword()) :: GenServer.on_start()
  def start_link(opts \\ []) when is_list(opts) do
    GenServer.start_link(__MODULE__, opts)
  end

  @doc """
  Attaches the calling process as the single remote peer for `endpoint`.

  The endpoint monitors the attached peer and automatically closes active
  connections (delivering `:closed` to socket owners) when the peer exits.
  Returns `:ok` for the first peer, `:already_attached` if another peer is
  already active, or `:closed` if the peer side has already closed.
  """
  @spec attach_peer(endpoint()) :: :ok | :already_attached | :closed
  def attach_peer(endpoint) when is_pid(endpoint) do
    call_endpoint(endpoint, {:attach_peer, self()}, :closed)
  end

  @doc """
  Pops the oldest frame sent by the socket owner on `endpoint` (or for a
  specific socket), returning `:empty` immediately if none is buffered.
  """
  @spec peer_take_sent(endpoint() | socket()) :: {:ok, term()} | :empty | {:error, term()}
  def peer_take_sent(%Socket{endpoint: endpoint, id: id}) do
    call_endpoint(endpoint, {:peer_take_sent, id, false}, {:error, :closed})
  end

  def peer_take_sent(endpoint) when is_pid(endpoint) do
    call_endpoint(endpoint, {:peer_take_sent, :first, false}, {:error, :closed})
  end

  @doc """
  Like `peer_take_sent/1`, but also returns the originating `%Socket{}` so peer
  harnesses can route replies back to the exact requesting socket.
  """
  @spec peer_take_sent_socket(endpoint() | socket()) ::
          {:ok, socket(), term()} | :empty | {:error, term()}
  def peer_take_sent_socket(%Socket{endpoint: endpoint, id: id}) do
    call_endpoint(endpoint, {:peer_take_sent, id, true}, {:error, :closed})
  end

  def peer_take_sent_socket(endpoint) when is_pid(endpoint) do
    call_endpoint(endpoint, {:peer_take_sent, :first, true}, {:error, :closed})
  end

  @doc """
  Pops the oldest outbound frame from any open connected socket on `endpoint`,
  skipping sockets that are already peer-closed or peer-errored.

  Returns `{:ok, socket, payload}`, `:empty` if no open socket has buffered
  outbound data, or `{:error, :closed}` if the peer side has closed.
  """
  @spec peer_take_sent_any(endpoint()) :: {:ok, socket(), term()} | :empty | {:error, term()}
  def peer_take_sent_any(endpoint) when is_pid(endpoint) do
    call_endpoint(endpoint, {:peer_take_sent, :any, true}, {:error, :closed})
  end

  @doc """
  Receives the next outbound frame sent by the socket owner on `endpoint` (or a
  specific socket), waiting up to `timeout` if the outbox is currently empty.

  Returns `{:ok, payload}`, `{:error, :timeout}`, or `{:error, :closed}` if the
  connection closes while waiting.
  """
  @spec peer_recv(endpoint() | socket(), timeout()) :: {:ok, term()} | {:error, term()}
  def peer_recv(target, timeout \\ :infinity)

  def peer_recv(%Socket{endpoint: endpoint, id: id}, timeout)
      when timeout == :infinity or (is_integer(timeout) and timeout >= 0) do
    call_endpoint(endpoint, {:peer_recv, id, timeout, false}, {:error, :closed})
  end

  def peer_recv(endpoint, timeout)
      when is_pid(endpoint) and
             (timeout == :infinity or (is_integer(timeout) and timeout >= 0)) do
    call_endpoint(endpoint, {:peer_recv, :first, timeout, false}, {:error, :closed})
  end

  def peer_recv(_target, _timeout) do
    {:error, :einval}
  end

  @doc """
  Like `peer_recv/2`, but also returns the originating `%Socket{}` so peer
  harnesses can route replies back to the exact requesting socket.
  """
  @spec peer_recv_socket(endpoint() | socket(), timeout()) ::
          {:ok, socket(), term()} | {:error, term()}
  def peer_recv_socket(target, timeout \\ :infinity)

  def peer_recv_socket(%Socket{endpoint: endpoint, id: id}, timeout)
      when timeout == :infinity or (is_integer(timeout) and timeout >= 0) do
    call_endpoint(endpoint, {:peer_recv, id, timeout, true}, {:error, :closed})
  end

  def peer_recv_socket(endpoint, timeout)
      when is_pid(endpoint) and
             (timeout == :infinity or (is_integer(timeout) and timeout >= 0)) do
    call_endpoint(endpoint, {:peer_recv, :first, timeout, true}, {:error, :closed})
  end

  def peer_recv_socket(_target, _timeout) do
    {:error, :einval}
  end

  @doc """
  Receives the next outbound frame from any open connected socket on `endpoint`
  (skipping sockets that are already peer-closed or peer-errored), waiting up to
  `timeout` if all open outboxes are currently empty.

  Returns `{:ok, socket, payload}`, `{:error, :timeout}`, or `{:error, :closed}`
  if the peer side closes or no open connections remain while waiting.
  """
  @spec peer_recv_any(endpoint(), timeout()) :: {:ok, socket(), term()} | {:error, term()}
  def peer_recv_any(endpoint, timeout \\ :infinity)

  def peer_recv_any(endpoint, timeout)
      when is_pid(endpoint) and
             (timeout == :infinity or (is_integer(timeout) and timeout >= 0)) do
    call_endpoint(endpoint, {:peer_recv, :any, timeout, true}, {:error, :closed})
  end

  def peer_recv_any(_endpoint, _timeout) do
    {:error, :einval}
  end

  @doc """
  Pushes `payload` from the peer side to the socket owner.

  Accepts binaries, iolists (normalized to binaries), or lightweight tuple
  frames (such as `{:tuple_frame, msg}` from `Cordial.Test.TupleCodec`).
  """
  @spec peer_send(endpoint() | socket(), term()) :: :ok | {:error, term()}
  def peer_send(%Socket{endpoint: endpoint, id: id}, payload) do
    case normalize_payload(payload) do
      {:ok, normalized} ->
        call_endpoint(endpoint, {:peer_send, id, normalized}, {:error, :closed})

      {:error, _} = err ->
        err
    end
  end

  def peer_send(endpoint, payload) when is_pid(endpoint) do
    case normalize_payload(payload) do
      {:ok, normalized} ->
        call_endpoint(endpoint, {:peer_send, :first, normalized}, {:error, :closed})

      {:error, _} = err ->
        err
    end
  end

  @doc """
  Pushes `payload` from the peer side to the first open connected socket on
  `endpoint`, skipping sockets that are already peer-closed or peer-errored.

  Accepts binaries, iolists (normalized to binaries), or lightweight tuple
  frames (such as `{:tuple_frame, msg}` from `Cordial.Test.TupleCodec`).
  Returns `:ok`, `{:error, :no_connection}` if no connections exist yet, or
  `{:error, :closed}` if the peer side has closed or only peer-closed or
  peer-errored sockets remain.
  """
  @spec peer_send_any(endpoint(), term()) :: :ok | {:error, term()}
  def peer_send_any(endpoint, payload) when is_pid(endpoint) do
    case normalize_payload(payload) do
      {:ok, normalized} ->
        call_endpoint(endpoint, {:peer_send, :any, normalized}, {:error, :closed})

      {:error, _} = err ->
        err
    end
  end

  @doc """
  Simulates the remote peer closing the connection (`:closed`).

  When called with an `endpoint` PID, closes all active connections and marks
  the endpoint's peer side as closed so subsequent `connect/2` calls return
  `{:error, :closed}`. When called with a specific `%Socket{}`, closes only
  that socket.
  """
  @spec peer_close(endpoint() | socket()) :: :ok
  def peer_close(%Socket{endpoint: endpoint, id: id}) do
    call_endpoint(endpoint, {:peer_close, id}, :ok)
  end

  def peer_close(endpoint) when is_pid(endpoint) do
    call_endpoint(endpoint, {:peer_close, :all}, :ok)
  end

  @doc """
  Simulates a transport error (`{:error, reason}`) from the remote peer.
  """
  @spec peer_error(endpoint() | socket(), term()) :: :ok | {:error, term()}
  def peer_error(%Socket{endpoint: endpoint, id: id}, reason) do
    call_endpoint(endpoint, {:peer_error, id, reason}, {:error, :closed})
  end

  def peer_error(endpoint, reason) when is_pid(endpoint) do
    call_endpoint(endpoint, {:peer_error, :first, reason}, {:error, :closed})
  end

  @doc """
  Configures the outcome (`:ok` or `{:error, reason}`) of future `upgrade_tls/3`
  calls on `endpoint` or a specific `%Socket{}`.
  """
  @spec set_tls_result(endpoint() | socket(), :ok | {:error, term()}) :: :ok | {:error, term()}
  def set_tls_result(%Socket{endpoint: endpoint, id: id}, result)
      when result == :ok or
             (is_tuple(result) and tuple_size(result) == 2 and elem(result, 0) == :error) do
    call_endpoint(endpoint, {:set_tls_result, id, result}, {:error, :closed})
  end

  def set_tls_result(endpoint, result)
      when is_pid(endpoint) and
             (result == :ok or
                (is_tuple(result) and tuple_size(result) == 2 and elem(result, 0) == :error)) do
    call_endpoint(endpoint, {:set_tls_result, :all, result}, {:error, :closed})
  end

  @doc """
  Configures the outcome (`:ok` or `{:error, reason}`) of future `connect/2`
  calls on `endpoint`.
  """
  @spec set_connect_result(endpoint(), :ok | {:error, term()}) :: :ok | {:error, term()}
  def set_connect_result(endpoint, result)
      when is_pid(endpoint) and
             (result == :ok or
                (is_tuple(result) and tuple_size(result) == 2 and elem(result, 0) == :error)) do
    call_endpoint(endpoint, {:set_connect_result, result}, {:error, :closed})
  end

  @doc """
  Opens a connection on `endpoint` owned by `owner` from the start, as if the
  caller had called `connect/2` and then `controlling_process/2`, in a single
  call. Honors `:connect_result` and `:single_connection` like `connect/2`.
  """
  @spec connect_for(endpoint(), pid()) :: {:ok, socket()} | {:error, term()}
  def connect_for(endpoint, owner) when is_pid(endpoint) and is_pid(owner) do
    call_endpoint(endpoint, {:connect, owner}, {:error, :closed})
  end

  # ---------------------------------------------------------------------------
  # Cordial.Transport callbacks
  # ---------------------------------------------------------------------------

  @impl Cordial.Transport
  def connect(endpoint, _timeout) when is_pid(endpoint) do
    call_endpoint(endpoint, {:connect, self()}, {:error, :closed})
  end

  def connect(invalid, _timeout) do
    {:error, {:invalid_endpoint, invalid}}
  end

  @impl Cordial.Transport
  def send(%Socket{endpoint: endpoint, id: id, tls?: tls?}, payload, _timeout) do
    case normalize_payload(payload) do
      {:ok, normalized} ->
        call_endpoint(endpoint, {:send, id, tls?, normalized}, {:error, :closed})

      {:error, _} = err ->
        err
    end
  end

  def send(_invalid, _payload, _timeout) do
    {:error, :invalid_socket}
  end

  @impl Cordial.Transport
  def recv(%Socket{endpoint: endpoint, id: id, tls?: tls?}, length, timeout)
      when is_integer(length) and length >= 0 and
             (timeout == :infinity or (is_integer(timeout) and timeout >= 0)) do
    call_endpoint(endpoint, {:recv, id, tls?, length, timeout}, {:error, :closed})
  end

  def recv(%Socket{}, _length, _timeout) do
    {:error, :einval}
  end

  def recv(_invalid, _length, _timeout) do
    {:error, :invalid_socket}
  end

  @impl Cordial.Transport
  def setopts(%Socket{endpoint: endpoint, id: id, tls?: tls?}, opts) when is_list(opts) do
    case parse_setopts(opts, nil) do
      {:ok, mode} ->
        call_endpoint(endpoint, {:setopts, id, tls?, mode}, {:error, :closed})

      {:error, _} = err ->
        err
    end
  end

  def setopts(%Socket{}, _opts) do
    {:error, :einval}
  end

  def setopts(_invalid, _opts) do
    {:error, :invalid_socket}
  end

  @impl Cordial.Transport
  def controlling_process(%Socket{endpoint: endpoint, id: id, tls?: tls?}, pid)
      when is_pid(pid) do
    case call_endpoint(
           endpoint,
           {:controlling_process_begin, id, tls?, self(), pid},
           {:error, :closed}
         ) do
      :ok ->
        :ok

      {:ok, nil} ->
        forward_queued_messages(id, tls?, pid)

      {:ok, handoff_ref} ->
        forward_queued_messages(id, tls?, pid)
        call_endpoint(endpoint, {:controlling_process_finish, id, handoff_ref}, :ok)

      {:error, _} = err ->
        err
    end
  end

  def controlling_process(%Socket{}, _pid) do
    {:error, :einval}
  end

  def controlling_process(_invalid, _pid) do
    {:error, :invalid_socket}
  end

  @impl Cordial.Transport
  def upgrade_tls(%Socket{endpoint: endpoint, id: id, tls?: tls?}, credentials, _timeout) do
    call_endpoint(endpoint, {:upgrade_tls, id, tls?, credentials}, {:error, :closed})
  end

  def upgrade_tls(_invalid, _credentials, _timeout) do
    {:error, :invalid_socket}
  end

  @impl Cordial.Transport
  def close(%Socket{endpoint: endpoint, id: id, tls?: tls?}) do
    call_endpoint(endpoint, {:close, id, tls?}, :ok)
  end

  def close(_invalid) do
    :ok
  end

  @impl Cordial.Transport
  def handle_msg({:fake_transport, id, tls?, {:data, data}}, %Socket{id: id, tls?: tls?}) do
    {:data, data}
  end

  def handle_msg({:fake_transport, id, tls?, :closed}, %Socket{id: id, tls?: tls?}) do
    :closed
  end

  def handle_msg({:fake_transport, id, tls?, {:error, reason}}, %Socket{id: id, tls?: tls?}) do
    {:error, reason}
  end

  def handle_msg(_msg, _sock) do
    :ignore
  end

  # ---------------------------------------------------------------------------
  # GenServer callbacks
  # ---------------------------------------------------------------------------

  @impl GenServer
  def init(opts) when is_list(opts) do
    state = %{
      connect_result: get_opt(opts, :connect_result, :ok),
      tls_result: get_opt(opts, :tls_result, :ok),
      notify: get_opt(opts, :notify, nil),
      single_connection: if(get_opt(opts, :single_connection, false), do: :open, else: nil),
      peer: nil,
      pending_peer_recv: nil,
      outbox: [],
      connections: []
    }

    {:ok, state}
  end

  @impl GenServer
  def handle_call({:attach_peer, peer_pid}, _from, state) do
    case state.peer do
      nil ->
        mon = Process.monitor(peer_pid)
        {:reply, :ok, %{state | peer: {peer_pid, mon}}}

      :closed ->
        {:reply, :closed, state}

      _other ->
        {:reply, :already_attached, state}
    end
  end

  def handle_call({:set_connect_result, result}, _from, state) do
    {:reply, :ok, %{state | connect_result: result}}
  end

  def handle_call({:set_tls_result, :all, result}, _from, state) do
    if state.peer == :closed do
      {:reply, {:error, :closed}, state}
    else
      connections = update_all_tls_result(state.connections, result)
      {:reply, :ok, %{state | tls_result: result, connections: connections}}
    end
  end

  def handle_call({:set_tls_result, id, result}, _from, state) do
    case find_conn(state.connections, id) do
      {:ok, conn} ->
        connections = replace_conn(state.connections, %{conn | tls_result: result})
        {:reply, :ok, %{state | connections: connections}}

      :error ->
        {:reply, {:error, :closed}, state}
    end
  end

  def handle_call({:connect, _owner}, from, %{single_connection: {:claimed, waiters}} = state) do
    {:noreply, %{state | single_connection: {:claimed, [from | waiters]}}}
  end

  def handle_call({:connect, _owner}, _from, %{single_connection: :armed} = state) do
    {:reply, {:error, :already_connected}, state}
  end

  def handle_call({:connect, owner}, _from, state) do
    cond do
      state.connect_result != :ok ->
        {:reply, state.connect_result, state}

      state.peer == :closed ->
        {:reply, {:error, :closed}, state}

      true ->
        id = make_ref()

        conn = %{
          id: id,
          owner: owner,
          owner_mon: Process.monitor(owner),
          active: false,
          handoff: nil,
          tls?: false,
          tls_result: state.tls_result,
          inbox: [],
          inbox_closed?: false,
          inbox_error: nil,
          pending_recv: nil
        }

        maybe_notify(state.notify, {:fake_transport_connected, id})
        sock = %Socket{endpoint: self(), id: id, tls?: false}

        next_peer_recv =
          bind_first_peer_recv(state.pending_peer_recv, state.connections, id)

        {:reply, {:ok, sock},
         %{
           state
           | connections: append(state.connections, conn),
             pending_peer_recv: next_peer_recv,
             single_connection: claim_single(state.single_connection)
         }}
    end
  end

  def handle_call({:send, id, tls?, payload}, _from, state) do
    case find_conn(state.connections, id) do
      :error ->
        {:reply, {:error, :closed}, state}

      {:ok, conn} ->
        cond do
          conn.tls? != tls? ->
            {:reply, {:error, :stale_socket}, state}

          conn.inbox_closed? ->
            {:reply, {:error, :closed}, state}

          true ->
            case conn.inbox_error do
              {:error, err} ->
                {:reply, {:error, err}, state}

              nil ->
                maybe_notify(state.notify, {:fake_transport_sent, id, payload})

                case satisfy_pending_peer_recv(
                       state.pending_peer_recv,
                       state.connections,
                       conn,
                       payload
                     ) do
                  {:matched, next_pending} ->
                    {:reply, :ok, %{state | pending_peer_recv: next_pending}}

                  :unmatched ->
                    {:reply, :ok, %{state | outbox: append(state.outbox, {id, payload})}}
                end
            end
        end
    end
  end

  def handle_call({:recv, id, tls?, length, timeout}, from, state) do
    case find_conn(state.connections, id) do
      :error ->
        {:reply, {:error, :closed}, state}

      {:ok, conn} ->
        cond do
          conn.tls? != tls? ->
            {:reply, {:error, :stale_socket}, state}

          conn.active != false or conn.handoff != nil ->
            {:reply, {:error, :einval}, state}

          conn.pending_recv != nil ->
            {:reply, {:error, :ealready}, state}

          true ->
            handle_recv(conn, length, timeout, from, state)
        end
    end
  end

  def handle_call({:setopts, id, tls?, mode}, _from, state) do
    state = arm_single(state)

    case find_conn(state.connections, id) do
      :error ->
        {:reply, {:error, :closed}, state}

      {:ok, conn} ->
        cond do
          conn.tls? != tls? ->
            {:reply, {:error, :stale_socket}, state}

          conn.pending_recv != nil ->
            {:reply, {:error, :einval}, state}

          true ->
            {next_mode, next_handoff} =
              if mode == nil, do: {conn.active, conn.handoff}, else: {mode, nil}

            case flush_active(%{conn | active: next_mode, handoff: next_handoff}) do
              {:keep, next_conn} ->
                {:reply, :ok, %{state | connections: replace_conn(state.connections, next_conn)}}

              {:drop, closed_conn} ->
                {:reply, :ok, drop_conn(state, closed_conn, {:error, :closed})}
            end
        end
    end
  end

  def handle_call({:controlling_process_begin, id, tls?, caller, new_owner}, _from, state) do
    case find_conn(state.connections, id) do
      :error ->
        {:reply, {:error, :closed}, state}

      {:ok, conn} ->
        cond do
          conn.tls? != tls? ->
            {:reply, {:error, :stale_socket}, state}

          conn.owner != caller ->
            {:reply, {:error, :not_owner}, state}

          new_owner == caller ->
            {:reply, :ok, state}

          true ->
            Process.demonitor(conn.owner_mon, [:flush])
            new_mon = Process.monitor(new_owner)

            effective_active =
              case conn.handoff do
                {_ref, saved_active} -> saved_active
                nil -> conn.active
              end

            {handoff_ref, next_handoff} =
              if effective_active == false do
                {nil, nil}
              else
                ref = make_ref()
                {ref, {ref, effective_active}}
              end

            next_conn = %{
              conn
              | owner: new_owner,
                owner_mon: new_mon,
                active: false,
                handoff: next_handoff
            }

            {:reply, {:ok, handoff_ref},
             %{state | connections: replace_conn(state.connections, next_conn)}}
        end
    end
  end

  def handle_call({:controlling_process_finish, id, handoff_ref}, _from, state) do
    case find_conn(state.connections, id) do
      {:ok, conn} ->
        case conn.handoff do
          {ref, saved_active} when ref == handoff_ref ->
            case flush_active(%{conn | active: saved_active, handoff: nil}) do
              {:keep, next_conn} ->
                {:reply, :ok, %{state | connections: replace_conn(state.connections, next_conn)}}

              {:drop, closed_conn} ->
                {:reply, :ok, drop_conn(state, closed_conn, {:error, :closed})}
            end

          _ ->
            {:reply, :ok, state}
        end

      :error ->
        {:reply, :ok, state}
    end
  end

  def handle_call({:upgrade_tls, id, tls?, credentials}, _from, state) do
    case find_conn(state.connections, id) do
      :error ->
        {:reply, {:error, :closed}, state}

      {:ok, conn} ->
        cond do
          conn.tls? != tls? ->
            {:reply, {:error, :stale_socket}, state}

          conn.tls? ->
            {:reply, {:error, :already_tls}, state}

          conn.pending_recv != nil ->
            {:reply, {:error, :einval}, state}

          conn.inbox_error != nil ->
            {:error, err} = conn.inbox_error
            {:reply, {:error, err}, drop_conn(state, conn, {:error, :closed})}

          conn.inbox_closed? ->
            {:reply, {:error, :closed}, drop_conn(state, conn, {:error, :closed})}

          conn.tls_result == :ok ->
            next_conn = %{conn | tls?: true}
            maybe_notify(state.notify, {:fake_transport_tls_upgraded, id, credentials})
            sock = %Socket{endpoint: self(), id: id, tls?: true}

            {:reply, {:ok, sock},
             %{state | connections: replace_conn(state.connections, next_conn)}}

          true ->
            {:error, reason} = conn.tls_result
            {:reply, {:error, reason}, drop_conn(state, conn, {:error, :closed})}
        end
    end
  end

  def handle_call({:close, id, tls?}, _from, state) do
    case find_conn(state.connections, id) do
      :error ->
        {:reply, :ok, state}

      {:ok, conn} ->
        if conn.tls? != tls? do
          {:reply, :ok, state}
        else
          fail_pending_recv(conn, {:error, :closed})
          maybe_notify(state.notify, {:fake_transport_closed, id})
          {:reply, :ok, drop_conn(state, conn, {:error, :closed})}
        end
    end
  end

  def handle_call({:peer_recv, :any, timeout, with_socket?}, from, state) do
    cond do
      state.pending_peer_recv != nil ->
        {:reply, {:error, :ealready}, state}

      state.peer == :closed ->
        {:reply, {:error, :closed}, state}

      true ->
        case take_any_outbox(state.outbox, state.connections) do
          {:ok, conn, item, next_outbox} ->
            reply = format_peer_item(conn, item, with_socket?)
            {:reply, reply, %{state | outbox: next_outbox}}

          :empty ->
            if state.connections != [] and not has_open_conn?(state.connections) do
              {:reply, {:error, :closed}, state}
            else
              park_peer_recv(state, from, :any, timeout, with_socket?)
            end
        end
    end
  end

  def handle_call({:peer_recv, target, timeout, with_socket?}, from, state) do
    cond do
      state.pending_peer_recv != nil ->
        {:reply, {:error, :ealready}, state}

      state.peer == :closed ->
        {:reply, {:error, :closed}, state}

      true ->
        case lookup_target(state, target) do
          {:ok, conn} ->
            case take_outbox_for_id(state.outbox, conn.id) do
              {:ok, item, next_outbox} ->
                reply = format_peer_item(conn, item, with_socket?)
                {:reply, reply, %{state | outbox: next_outbox}}

              :empty ->
                if conn.inbox_closed? or conn.inbox_error != nil do
                  {:reply, {:error, :closed}, state}
                else
                  effective_target = if target == :first, do: conn.id, else: target
                  park_peer_recv(state, from, effective_target, timeout, with_socket?)
                end
            end

          :closed ->
            {:reply, {:error, :closed}, state}

          :no_connection ->
            park_peer_recv(state, from, target, timeout, with_socket?)
        end
    end
  end

  def handle_call({:peer_take_sent, :any, with_socket?}, _from, state) do
    if state.peer == :closed do
      {:reply, {:error, :closed}, state}
    else
      case take_any_outbox(state.outbox, state.connections) do
        {:ok, conn, item, next_outbox} ->
          reply = format_peer_item(conn, item, with_socket?)
          {:reply, reply, %{state | outbox: next_outbox}}

        :empty ->
          {:reply, :empty, state}
      end
    end
  end

  def handle_call({:peer_take_sent, target, with_socket?}, _from, state) do
    case lookup_target(state, target) do
      {:ok, conn} ->
        case take_outbox_for_id(state.outbox, conn.id) do
          {:ok, item, next_outbox} ->
            reply = format_peer_item(conn, item, with_socket?)
            {:reply, reply, %{state | outbox: next_outbox}}

          :empty ->
            {:reply, :empty, state}
        end

      :no_connection ->
        if state.peer == :closed do
          {:reply, {:error, :closed}, state}
        else
          {:reply, :empty, state}
        end

      :closed ->
        {:reply, {:error, :closed}, state}
    end
  end

  def handle_call({:peer_send, target, payload}, _from, state) do
    case lookup_target(state, target) do
      {:ok, conn} ->
        cond do
          conn.inbox_closed? ->
            {:reply, {:error, :closed}, state}

          conn.inbox_error != nil ->
            {:error, err} = conn.inbox_error
            {:reply, {:error, err}, state}

          true ->
            next_conn = %{conn | inbox: append(conn.inbox, payload)}

            case deliver_inbound(next_conn) do
              {:keep, updated_conn} ->
                {:reply, :ok,
                 %{state | connections: replace_conn(state.connections, updated_conn)}}

              {:drop, closed_conn} ->
                {:reply, :ok, drop_conn(state, closed_conn, {:error, :closed})}
            end
        end

      :no_connection ->
        if state.peer == :closed do
          {:reply, {:error, :closed}, state}
        else
          {:reply, {:error, :no_connection}, state}
        end

      :closed ->
        {:reply, {:error, :closed}, state}
    end
  end

  def handle_call({:peer_close, :all}, _from, state) do
    demonitor_peer(state.peer)
    fail_pending_peer_recv(state.pending_peer_recv, {:error, :closed})
    connections = close_all_from_peer(state.connections)
    outbox = prune_outbox(state.outbox, connections)

    {:reply, :ok,
     %{state | peer: :closed, pending_peer_recv: nil, outbox: outbox, connections: connections}}
  end

  def handle_call({:peer_close, id}, _from, state) do
    case find_conn(state.connections, id) do
      :error ->
        {:reply, :ok, state}

      {:ok, conn} ->
        case apply_peer_close(conn) do
          {:keep, next_conn} ->
            next_conns = replace_conn(state.connections, next_conn)

            next_peer_recv =
              fail_peer_recv_for_id(state.pending_peer_recv, id, next_conns, {:error, :closed})

            {:reply, :ok, %{state | connections: next_conns, pending_peer_recv: next_peer_recv}}

          {:drop, closed_conn} ->
            {:reply, :ok, drop_conn(state, closed_conn, {:error, :closed})}
        end
    end
  end

  def handle_call({:peer_error, target, reason}, _from, state) do
    case lookup_target(state, target) do
      {:ok, conn} ->
        case apply_peer_error(conn, reason) do
          {:keep, next_conn} ->
            next_conns = replace_conn(state.connections, next_conn)

            next_peer_recv =
              fail_peer_recv_for_id(
                state.pending_peer_recv,
                conn.id,
                next_conns,
                {:error, :closed}
              )

            {:reply, :ok, %{state | connections: next_conns, pending_peer_recv: next_peer_recv}}

          {:drop, closed_conn} ->
            {:reply, :ok, drop_conn(state, closed_conn, {:error, :closed})}
        end

      :no_connection ->
        {:reply, {:error, :no_connection}, state}

      :closed ->
        {:reply, {:error, :closed}, state}
    end
  end

  @impl GenServer
  def handle_info(
        {:peer_recv_timeout, ref},
        %{pending_peer_recv: {from, mon, _target, ref, _timer, _with_socket?}} = state
      ) do
    Process.demonitor(mon, [:flush])
    GenServer.reply(from, {:error, :timeout})
    {:noreply, %{state | pending_peer_recv: nil}}
  end

  def handle_info({:peer_recv_timeout, _ref}, state) do
    {:noreply, state}
  end

  def handle_info({:recv_timeout, id, ref}, state) do
    case find_conn(state.connections, id) do
      {:ok, %{pending_recv: {from, mon, _len, ^ref, _timer}} = conn} ->
        Process.demonitor(mon, [:flush])
        GenServer.reply(from, {:error, :timeout})
        next_conn = %{conn | pending_recv: nil}
        {:noreply, %{state | connections: replace_conn(state.connections, next_conn)}}

      _ ->
        {:noreply, state}
    end
  end

  def handle_info({:DOWN, mon, :process, pid, _reason}, %{peer: {pid, mon}} = state) do
    fail_pending_peer_recv(state.pending_peer_recv, {:error, :closed})
    connections = close_all_from_peer(state.connections)
    outbox = prune_outbox(state.outbox, connections)

    {:noreply,
     %{state | peer: :closed, pending_peer_recv: nil, outbox: outbox, connections: connections}}
  end

  def handle_info(
        {:DOWN, mon, :process, _pid, _reason},
        %{pending_peer_recv: {_from, mon, _target, _ref, timer, _with_socket?}} = state
      ) do
    cancel_timer(timer)
    {:noreply, %{state | pending_peer_recv: nil}}
  end

  def handle_info({:DOWN, mon, :process, _pid, _reason}, state) do
    case clear_pending_recv_by_mon(state.connections, mon) do
      {:cleared, next_conns} ->
        {:noreply, %{state | connections: next_conns}}

      :not_found ->
        {connections, removed_id} = remove_conn_by_owner_mon(state.connections, mon)
        outbox = drop_outbox_for_id(state.outbox, removed_id)

        next_peer_recv =
          maybe_fail_peer_recv(
            state.pending_peer_recv,
            removed_id,
            connections,
            {:error, :closed}
          )

        {:noreply,
         %{state | connections: connections, outbox: outbox, pending_peer_recv: next_peer_recv}}
    end
  end

  def handle_info(_other, state) do
    {:noreply, state}
  end

  # ---------------------------------------------------------------------------
  # Receive & delivery helpers
  # ---------------------------------------------------------------------------

  defp handle_recv(conn, length, timeout, {caller_pid, _tag} = from, state) do
    case try_take_recv(conn.inbox, length) do
      {:ok, data, rest} ->
        next_conn = %{conn | inbox: rest}
        {:reply, {:ok, data}, %{state | connections: replace_conn(state.connections, next_conn)}}

      {:error, reason} ->
        {:reply, {:error, reason}, state}

      :need_more ->
        cond do
          match?({:error, _}, conn.inbox_error) ->
            {:error, err} = conn.inbox_error
            {:reply, {:error, err}, drop_conn(state, conn, {:error, :closed})}

          conn.inbox_closed? ->
            {:reply, {:error, :closed}, drop_conn(state, conn, {:error, :closed})}

          timeout == 0 ->
            {:reply, {:error, :timeout}, state}

          timeout == :infinity ->
            caller_mon = Process.monitor(caller_pid)
            next_conn = %{conn | pending_recv: {from, caller_mon, length, nil, nil}}
            {:noreply, %{state | connections: replace_conn(state.connections, next_conn)}}

          true ->
            caller_mon = Process.monitor(caller_pid)
            ref = make_ref()
            timer = Process.send_after(self(), {:recv_timeout, conn.id, ref}, timeout)
            next_conn = %{conn | pending_recv: {from, caller_mon, length, ref, timer}}
            {:noreply, %{state | connections: replace_conn(state.connections, next_conn)}}
        end
    end
  end

  defp park_peer_recv(state, _from, _target, 0, _with_socket?) do
    {:reply, {:error, :timeout}, state}
  end

  defp park_peer_recv(state, {waiter_pid, _tag} = from, target, :infinity, with_socket?) do
    mon = Process.monitor(waiter_pid)
    {:noreply, %{state | pending_peer_recv: {from, mon, target, nil, nil, with_socket?}}}
  end

  defp park_peer_recv(state, {waiter_pid, _tag} = from, target, timeout, with_socket?) do
    mon = Process.monitor(waiter_pid)
    ref = make_ref()
    timer = Process.send_after(self(), {:peer_recv_timeout, ref}, timeout)
    {:noreply, %{state | pending_peer_recv: {from, mon, target, ref, timer, with_socket?}}}
  end

  defp deliver_inbound(%{pending_recv: {from, mon, length, _ref, timer}} = conn) do
    case try_take_recv(conn.inbox, length) do
      {:ok, data, rest} ->
        cancel_timer(timer)
        Process.demonitor(mon, [:flush])
        GenServer.reply(from, {:ok, data})
        {:keep, %{conn | inbox: rest, pending_recv: nil}}

      {:error, reason} ->
        cancel_timer(timer)
        Process.demonitor(mon, [:flush])
        GenServer.reply(from, {:error, reason})
        {:keep, %{conn | pending_recv: nil}}

      :need_more ->
        {:keep, conn}
    end
  end

  defp deliver_inbound(conn) do
    flush_active(conn)
  end

  defp flush_active(%{active: false} = conn), do: {:keep, conn}

  defp flush_active(%{active: :once, inbox: [item | rest]} = conn) do
    Kernel.send(conn.owner, {:fake_transport, conn.id, conn.tls?, {:data, item}})
    {:keep, %{conn | active: false, inbox: rest}}
  end

  defp flush_active(%{active: :once, inbox: [], inbox_error: {:error, err}} = conn) do
    Kernel.send(conn.owner, {:fake_transport, conn.id, conn.tls?, {:error, err}})
    {:drop, conn}
  end

  defp flush_active(%{active: :once, inbox: [], inbox_closed?: true} = conn) do
    Kernel.send(conn.owner, {:fake_transport, conn.id, conn.tls?, :closed})
    {:drop, conn}
  end

  defp flush_active(%{active: :once} = conn), do: {:keep, conn}

  defp flush_active(%{active: true, inbox: inbox} = conn) do
    flush_active_all(inbox, %{conn | inbox: []})
  end

  defp flush_active_all([], %{inbox_error: {:error, err}} = conn) do
    Kernel.send(conn.owner, {:fake_transport, conn.id, conn.tls?, {:error, err}})
    {:drop, conn}
  end

  defp flush_active_all([], %{inbox_closed?: true} = conn) do
    Kernel.send(conn.owner, {:fake_transport, conn.id, conn.tls?, :closed})
    {:drop, conn}
  end

  defp flush_active_all([], conn), do: {:keep, conn}

  defp flush_active_all([item | rest], conn) do
    Kernel.send(conn.owner, {:fake_transport, conn.id, conn.tls?, {:data, item}})
    flush_active_all(rest, conn)
  end

  defp apply_peer_close(%{pending_recv: {from, mon, _len, _ref, timer}} = conn) do
    cancel_timer(timer)
    Process.demonitor(mon, [:flush])
    GenServer.reply(from, {:error, :closed})
    {:drop, %{conn | pending_recv: nil}}
  end

  defp apply_peer_close(conn) do
    flush_active(%{conn | inbox_closed?: true})
  end

  defp apply_peer_error(%{pending_recv: {from, mon, _len, _ref, timer}} = conn, reason) do
    cancel_timer(timer)
    Process.demonitor(mon, [:flush])
    GenServer.reply(from, {:error, reason})
    {:drop, %{conn | pending_recv: nil}}
  end

  defp apply_peer_error(conn, reason) do
    flush_active(%{conn | inbox_error: {:error, reason}})
  end

  defp close_all_from_peer([]), do: []

  defp close_all_from_peer([conn | rest]) do
    case apply_peer_close(conn) do
      {:keep, next_conn} ->
        [next_conn | close_all_from_peer(rest)]

      {:drop, closed_conn} ->
        cleanup_conn(closed_conn)
        close_all_from_peer(rest)
    end
  end

  defp try_take_recv([], _length), do: :need_more

  defp try_take_recv([head | rest], 0) when is_binary(head) do
    {bin, remaining} = collect_leading_binaries(rest, head)
    {:ok, bin, remaining}
  end

  defp try_take_recv([head | rest], 0) do
    {:ok, head, rest}
  end

  defp try_take_recv([head | rest], length) when is_binary(head) and length > 0 do
    {bin, remaining} = collect_leading_binaries(rest, head)

    if byte_size(bin) >= length do
      <<chunk::binary-size(length), tail::binary>> = bin
      next_inbox = if tail == <<>>, do: remaining, else: [tail | remaining]
      {:ok, chunk, next_inbox}
    else
      case remaining do
        [] -> :need_more
        [_non_binary | _] -> {:error, :invalid_frame}
      end
    end
  end

  defp try_take_recv([_non_binary | _rest], length) when length > 0 do
    {:error, :invalid_frame}
  end

  defp collect_leading_binaries([next | rest], acc) when is_binary(next) do
    collect_leading_binaries(rest, <<acc::binary, next::binary>>)
  end

  defp collect_leading_binaries(rest, acc), do: {acc, rest}

  # ---------------------------------------------------------------------------
  # Utility helpers (pure recursion, no Enum/Keyword protocol dispatch)
  # ---------------------------------------------------------------------------

  defp forward_queued_messages(id, tls?, new_owner) do
    receive do
      {:fake_transport, ^id, ^tls?, _event} = msg ->
        Kernel.send(new_owner, msg)
        forward_queued_messages(id, tls?, new_owner)
    after
      0 -> :ok
    end
  end

  defp call_endpoint(endpoint, request, on_stopped) do
    GenServer.call(endpoint, request, :infinity)
  catch
    :exit, {:noproc, _} -> on_stopped
    :exit, {:normal, _} -> on_stopped
    :exit, {:shutdown, _} -> on_stopped
    :exit, {{:shutdown, _}, _} -> on_stopped
    :exit, {:killed, _} -> on_stopped
  end

  defp normalize_payload(payload) when is_binary(payload), do: {:ok, payload}

  defp normalize_payload(payload) when is_list(payload) do
    {:ok, :erlang.iolist_to_binary(payload)}
  catch
    :error, :badarg -> {:error, :einval}
  end

  defp normalize_payload(payload) when is_tuple(payload), do: {:ok, payload}
  defp normalize_payload(_invalid), do: {:error, :einval}

  defp parse_setopts([], mode), do: {:ok, mode}

  defp parse_setopts([{:active, mode} | rest], _prev) when mode in [false, :once, true] do
    parse_setopts(rest, mode)
  end

  defp parse_setopts([opt | _rest], _prev) do
    {:error, {:invalid_option, opt}}
  end

  defp format_peer_item(_conn, item, false), do: {:ok, item}

  defp format_peer_item(%{id: id, tls?: tls?}, item, true) do
    {:ok, %Socket{endpoint: self(), id: id, tls?: tls?}, item}
  end

  defp lookup_target(%{connections: [conn | _]}, :first), do: {:ok, conn}
  defp lookup_target(%{connections: []}, :first), do: :no_connection
  defp lookup_target(%{peer: :closed}, :any), do: :closed
  defp lookup_target(%{connections: []}, :any), do: :no_connection

  defp lookup_target(%{connections: conns}, :any) do
    case find_open_conn(conns) do
      {:ok, conn} -> {:ok, conn}
      :error -> :closed
    end
  end

  defp lookup_target(%{connections: conns}, id) do
    case find_conn(conns, id) do
      {:ok, conn} -> {:ok, conn}
      :error -> :closed
    end
  end

  defp take_any_outbox([], _conns), do: :empty

  defp take_any_outbox([{id, item} = entry | rest], conns) do
    case find_conn(conns, id) do
      {:ok, %{inbox_closed?: false, inbox_error: nil} = conn} ->
        {:ok, conn, item, rest}

      _closed_or_errored ->
        case take_any_outbox(rest, conns) do
          {:ok, matched, matched_item, next_rest} ->
            {:ok, matched, matched_item, [entry | next_rest]}

          :empty ->
            :empty
        end
    end
  end

  defp take_outbox_for_id([], _id), do: :empty
  defp take_outbox_for_id([{id, item} | rest], id), do: {:ok, item, rest}

  defp take_outbox_for_id([other | rest], id) do
    case take_outbox_for_id(rest, id) do
      {:ok, item, next_rest} -> {:ok, item, [other | next_rest]}
      :empty -> :empty
    end
  end

  defp drop_outbox_for_id(outbox, nil), do: outbox
  defp drop_outbox_for_id([], _id), do: []
  defp drop_outbox_for_id([{id, _item} | rest], id), do: drop_outbox_for_id(rest, id)
  defp drop_outbox_for_id([other | rest], id), do: [other | drop_outbox_for_id(rest, id)]

  defp prune_outbox([], _conns), do: []

  defp prune_outbox([{id, _item} = entry | rest], conns) do
    case find_conn(conns, id) do
      {:ok, _conn} -> [entry | prune_outbox(rest, conns)]
      :error -> prune_outbox(rest, conns)
    end
  end

  defp has_open_conn?([]), do: false
  defp has_open_conn?([%{inbox_closed?: false, inbox_error: nil} | _rest]), do: true
  defp has_open_conn?([_closed_or_errored | rest]), do: has_open_conn?(rest)

  defp find_open_conn([]), do: :error
  defp find_open_conn([%{inbox_closed?: false, inbox_error: nil} = conn | _rest]), do: {:ok, conn}
  defp find_open_conn([_closed_or_errored | rest]), do: find_open_conn(rest)

  defp first_conn_id([%{id: id} | _]), do: id
  defp first_conn_id([]), do: nil

  defp claim_single(:open), do: {:claimed, []}
  defp claim_single(other), do: other

  defp arm_single(%{single_connection: {:claimed, waiters}} = state) do
    :ok = reply_already_connected(waiters)
    %{state | single_connection: :armed}
  end

  defp arm_single(state), do: state

  defp reply_already_connected([]), do: :ok

  defp reply_already_connected([from | rest]) do
    GenServer.reply(from, {:error, :already_connected})
    reply_already_connected(rest)
  end

  defp find_conn([], _id), do: :error
  defp find_conn([%{id: id} = conn | _rest], id), do: {:ok, conn}
  defp find_conn([_other | rest], id), do: find_conn(rest, id)

  defp replace_conn([], _updated), do: []
  defp replace_conn([%{id: id} | rest], %{id: id} = updated), do: [updated | rest]
  defp replace_conn([other | rest], updated), do: [other | replace_conn(rest, updated)]

  defp remove_conn([], _id), do: []
  defp remove_conn([%{id: id} | rest], id), do: rest
  defp remove_conn([other | rest], id), do: [other | remove_conn(rest, id)]

  defp drop_conn(state, conn, peer_reply) do
    cleanup_conn(conn)
    next_conns = remove_conn(state.connections, conn.id)
    next_outbox = drop_outbox_for_id(state.outbox, conn.id)

    next_peer_recv =
      maybe_fail_peer_recv(state.pending_peer_recv, conn.id, next_conns, peer_reply)

    %{state | connections: next_conns, outbox: next_outbox, pending_peer_recv: next_peer_recv}
  end

  defp clear_pending_recv_by_mon([], _mon), do: :not_found

  defp clear_pending_recv_by_mon(
         [%{pending_recv: {_from, mon, _len, _ref, timer}} = conn | rest],
         mon
       ) do
    cancel_timer(timer)
    {:cleared, [%{conn | pending_recv: nil} | rest]}
  end

  defp clear_pending_recv_by_mon([other | rest], mon) do
    case clear_pending_recv_by_mon(rest, mon) do
      {:cleared, next_rest} -> {:cleared, [other | next_rest]}
      :not_found -> :not_found
    end
  end

  defp remove_conn_by_owner_mon([], _mon), do: {[], nil}

  defp remove_conn_by_owner_mon([%{owner_mon: mon, id: id} = conn | rest], mon) do
    fail_pending_recv(conn, {:error, :closed})
    {rest, id}
  end

  defp remove_conn_by_owner_mon([other | rest], mon) do
    {next_rest, removed_id} = remove_conn_by_owner_mon(rest, mon)
    {[other | next_rest], removed_id}
  end

  defp bind_first_peer_recv({from, mon, :first, ref, timer, with_socket?}, [], id) do
    {from, mon, id, ref, timer, with_socket?}
  end

  defp bind_first_peer_recv(pending, _conns, _id), do: pending

  defp satisfy_pending_peer_recv(nil, _conns, _conn, _payload), do: :unmatched

  defp satisfy_pending_peer_recv(
         {from, mon, target, _ref, timer, with_socket?},
         conns,
         %{id: id} = conn,
         payload
       ) do
    if target == :any or target == id or (target == :first and first_conn_id(conns) == id) do
      cancel_timer(timer)
      Process.demonitor(mon, [:flush])
      GenServer.reply(from, format_peer_item(conn, payload, with_socket?))
      {:matched, nil}
    else
      :unmatched
    end
  end

  defp fail_peer_recv_for_id(nil, _id, _conns, _reply), do: nil

  defp fail_peer_recv_for_id({from, mon, id, _ref, timer, _with_socket?}, id, _conns, reply) do
    cancel_timer(timer)
    Process.demonitor(mon, [:flush])
    GenServer.reply(from, reply)
    nil
  end

  defp fail_peer_recv_for_id(
         {from, mon, :any, _ref, timer, _with_socket?} = pending,
         _id,
         conns,
         reply
       ) do
    if has_open_conn?(conns) do
      pending
    else
      cancel_timer(timer)
      Process.demonitor(mon, [:flush])
      GenServer.reply(from, reply)
      nil
    end
  end

  defp fail_peer_recv_for_id(pending, _id, _conns, _reply), do: pending

  defp maybe_fail_peer_recv(nil, _removed_id, _conns, _reply), do: nil
  defp maybe_fail_peer_recv(pending, nil, _conns, _reply), do: pending

  defp maybe_fail_peer_recv(
         {from, mon, :any, _ref, timer, _with_socket?} = pending,
         _removed_id,
         conns,
         reply
       ) do
    if has_open_conn?(conns) do
      pending
    else
      cancel_timer(timer)
      Process.demonitor(mon, [:flush])
      GenServer.reply(from, reply)
      nil
    end
  end

  defp maybe_fail_peer_recv(
         {from, mon, target, _ref, timer, _with_socket?},
         removed_id,
         [],
         reply
       )
       when target == :first or target == removed_id do
    cancel_timer(timer)
    Process.demonitor(mon, [:flush])
    GenServer.reply(from, reply)
    nil
  end

  defp maybe_fail_peer_recv(
         {from, mon, removed_id, _ref, timer, _with_socket?},
         removed_id,
         _conns,
         reply
       ) do
    cancel_timer(timer)
    Process.demonitor(mon, [:flush])
    GenServer.reply(from, reply)
    nil
  end

  defp maybe_fail_peer_recv(pending, _removed_id, _conns, _reply), do: pending

  defp fail_pending_peer_recv(nil, _reply), do: :ok

  defp fail_pending_peer_recv({from, mon, _target, _ref, timer, _with_socket?}, reply) do
    cancel_timer(timer)
    Process.demonitor(mon, [:flush])
    GenServer.reply(from, reply)
    :ok
  end

  defp update_all_tls_result([], _result), do: []

  defp update_all_tls_result([conn | rest], result) do
    [%{conn | tls_result: result} | update_all_tls_result(rest, result)]
  end

  defp fail_pending_recv(%{pending_recv: nil}, _reply), do: :ok

  defp fail_pending_recv(%{pending_recv: {from, mon, _len, _ref, timer}}, reply) do
    cancel_timer(timer)
    Process.demonitor(mon, [:flush])
    GenServer.reply(from, reply)
    :ok
  end

  defp cleanup_conn(%{owner_mon: mon}) do
    Process.demonitor(mon, [:flush])
    :ok
  end

  defp demonitor_peer({_pid, mon}) do
    Process.demonitor(mon, [:flush])
    :ok
  end

  defp demonitor_peer(_), do: :ok

  defp cancel_timer(nil), do: :ok

  defp cancel_timer(timer) do
    Process.cancel_timer(timer, info: false)
    :ok
  end

  defp maybe_notify(nil, _msg), do: :ok
  defp maybe_notify(pid, msg) when is_pid(pid), do: Kernel.send(pid, msg)

  defp get_opt([], _key, default), do: default
  defp get_opt([{key, val} | _rest], key, _default), do: val
  defp get_opt([_other | rest], key, default), do: get_opt(rest, key, default)

  defp append([], item), do: [item]
  defp append([h | t], item), do: [h | append(t, item)]
end
