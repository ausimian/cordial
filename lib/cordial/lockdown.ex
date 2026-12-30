defmodule Cordial.Lockdown do
  @moduledoc """
  Stateful `lockdownd` client. The connection worker handles setup
  and delegates protocol calls to `Cordial.Server.LockdownConn`.

  Manages connecting to `lockdownd` (port `62078`) over `usbmuxd`, request
  serialization, `StartSession`, mid-stream TLS upgrade, `StartService`,
  pairing (`Pair`, `ValidatePair`, `Unpair`), and `StopSession`.

  Each connection is one GenServer. It keeps the cached pair record separate
  from the device and route. The pid returned by `open/2` and `start_link/1`
  is that process. Use sessions only on the node that opened them. Each
  operation resolves a registered name once and rejects remote PIDs.
  Serialising a session or transferring it to another VM is unsupported.

  Use `with_connection/3` for inspection or pairing and `Cordial.with_session/3`
  for scoped authenticated work. For a longer lifetime, `open/2` starts an
  unlinked temporary worker that you stop explicitly with `stop/2`. Use
  `start_link/1` and `await_ready/1` for a connection in your supervision tree.
  """

  @behaviour GenServer

  alias Cordial.Codec.Length
  alias Cordial.{Deadline, Device, Error, Options, Usbmux, Worker}
  alias Cordial.Server.LockdownConn
  alias Cordial.Transport.{PairRecord, Socket}

  @default_timeout 5_000
  @stop_conn_timeout 1_000
  @cleanup_timeout 2_000

  # Public protocol fields permitted in `Pair`, `ValidatePair`, and `Unpair`
  # wire requests. Private keys (`HostPrivateKey`, `RootPrivateKey`) and
  # `EscrowBag` are never transmitted to `lockdownd`.
  @wire_pair_record_fields [
    "DeviceCertificate",
    "HostCertificate",
    "RootCertificate",
    "HostID",
    "SystemBUID",
    "WiFiMACAddress"
  ]

  @type context :: %{
          conn: pid(),
          device: Device.t(),
          endpoint: Cordial.Transport.endpoint(),
          transport: module()
        }

  @doc """
  Returns a `:temporary` supervisor child specification for `Cordial.Lockdown`.
  """
  @spec child_spec(keyword()) :: Supervisor.child_spec()
  def child_spec(opts) do
    cfg = linked_config!(opts)

    %{
      id: cfg.name || __MODULE__,
      start: {__MODULE__, :start_worker, [fn -> cfg end, nil, nil]},
      restart: :temporary
    }
  end

  # ---------------------------------------------------------------------------
  # Lifecycle API
  # ---------------------------------------------------------------------------

  @doc """
  Opens a `lockdownd` connection to `target` (`%Cordial.Device{}` or UDID) as
  an unlinked `:temporary` worker under `Cordial.WorkerSupervisor` (or the
  `DynamicSupervisor` specified via `:supervisor`).

  Waits for device resolution, tunnel establishment and active-once delivery.
  The worker opens its own socket and exchanges usbmuxd requests synchronously.
  If the caller exits before activation, setup is cancelled.

  Discovered devices supply their own endpoint and transport. Conflicting
  overrides raise `ArgumentError` before connecting.

  ## Options

    * `:endpoint` — `usbmuxd` endpoint (default `{:local, "/var/run/usbmuxd"}`).
    * `:pair_record` — optional pair record map or `%Cordial.Transport.PairRecord{}`.
    * `:supervisor` — local `DynamicSupervisor` name or PID (default `Cordial.WorkerSupervisor`).
    * `:timeout` — connect/setup timeout in milliseconds or `:infinity` (default `5_000`).
    * `:owner` — optional PID whose exit stops the worker, including during setup.
      By default the connection can outlive its opener after activation.
    * `:name` — optional `GenServer` registration name.
    * `:max_frame_size` — optional maximum `lockdownd` frame size in bytes.
    * `:transport` — optional `Cordial.Transport` module (default `Cordial.Transport.Socket`).
    * `:codec` — optional `Cordial.Codec` module (default `Cordial.Codec.Length`).
  """
  @spec open(Device.t() | String.t(), keyword()) :: {:ok, pid()} | {:error, Error.t()}
  def open(target, opts \\ []) do
    do_open(target, Options.validate!(opts, :open))
  end

  defp do_open(target, opts) do
    {supervisor, opts} = Keyword.pop(opts, :supervisor, Cordial.WorkerSupervisor)

    cfg = config!(target, opts)
    deadline = Deadline.new(cfg.timeout)
    ref = make_ref()

    spec = %{
      id: __MODULE__,
      start: {__MODULE__, :start_worker, [fn -> cfg end, {self(), ref}, deadline]},
      restart: :temporary
    }

    with {:ok, pid} <- check_start(Worker.start_child(supervisor, spec)), do: await_open(pid, ref)
  end

  @doc """
  Runs `fun.(conn)` on a fresh connection in the `:connected` phase.

  Use this for device inspection or pairing before authentication. Setup
  accepts the options of `open/2` except `:owner`. The calling process owns
  the worker. No pair record is read and no session starts automatically.

      Cordial.Lockdown.with_connection(device, &Cordial.Lockdown.query_type/1)

      Cordial.Lockdown.with_connection(udid, [pair_record: record], fn conn ->
        Cordial.Lockdown.pair(conn)
      end)

  The timeout applies to setup. A setup error skips the callback. Otherwise
  the callback runs in the caller and its result, exception, throw or exit
  propagates unchanged. Cleanup waits up to two seconds for the worker to
  stop and close the socket. If it stalls, teardown continues in the
  background. The owner monitor also stops the worker if the caller dies.

  If you call `start_session/2` yourself, cleanup still closes the connection
  without sending `StopSession`. Call `stop_session/2` in the callback if you
  need that exchange, or use `Cordial.with_session/3` for managed authentication.
  """
  @spec with_connection(Device.t() | String.t(), (pid() -> result)) ::
          result | {:error, Error.t()}
        when result: term()
  @spec with_connection(Device.t() | String.t(), keyword(), (pid() -> result)) ::
          result | {:error, Error.t()}
        when result: term()
  def with_connection(target, opts \\ [], fun) when is_function(fun, 1) do
    opts = Options.validate!(opts, :scoped_connection)
    with_owned_connection(target, opts, :infinity, fun)
  end

  @doc false
  # Callers must validate options before entering this scope. Authenticated
  # operations also limit synchronous teardown to their remaining budget.
  def with_owned_connection(target, opts, cleanup_deadline, fun) do
    with {:ok, conn} <- do_open(target, Keyword.put(opts, :owner, self())) do
      try do
        fun.(conn)
      after
        stop_ephemeral_conn(conn, cleanup_deadline)
      end
    end
  end

  defp stop_ephemeral_conn(conn, deadline) do
    case cleanup_timeout(deadline) do
      0 ->
        stop_ephemeral_conn_async(conn)

      timeout ->
        try do
          :ok = stop(conn, timeout)
        catch
          :exit, :timeout -> stop_ephemeral_conn_async(conn)
          :exit, {:timeout, _} -> stop_ephemeral_conn_async(conn)
          :error, :timeout_value -> stop_ephemeral_conn_async(conn)
          :exit, _ -> Worker.kill(conn)
        end
    end
  end

  defp stop_ephemeral_conn_async(conn) do
    spawn(fn ->
      try do
        :ok = stop(conn, @cleanup_timeout)
      catch
        :exit, _ -> Worker.kill(conn)
        :error, :timeout_value -> Worker.kill(conn)
      end
    end)

    :ok
  end

  @doc false
  def cleanup_timeout(:infinity), do: @cleanup_timeout
  def cleanup_timeout(deadline), do: min(Deadline.remaining(deadline), @cleanup_timeout)

  defp check_start({:error, %Error{reason: :invalid_option, detail: :endpoint}}),
    do: raise(ArgumentError, "invalid endpoint")

  defp check_start(result), do: result

  defp await_open(pid, ref) do
    mon = Process.monitor(pid)

    receive do
      {^ref, :ok} ->
        Process.demonitor(mon, [:flush])
        {:ok, pid}

      {^ref, error} ->
        receive do
          {:DOWN, ^mon, :process, ^pid, _} -> error
        end

      {:DOWN, ^mon, :process, ^pid, _} ->
        {:error, Error.new(:closed)}
    end
  end

  @doc false
  # OTP can include child arguments in errors and supervisor reports.
  # Keep the configuration (including the pair record) out of their text.
  def start_worker(get_config, from, deadline) do
    cfg = get_config.()
    deadline = deadline || Deadline.new(cfg.timeout)

    if Deadline.remaining(deadline) == 0 do
      {:error, Error.new(:timeout)}
    else
      case GenServer.start_link(__MODULE__, {get_config, from, deadline}, name: cfg.name) do
        :ignore -> {:error, Error.new(:invalid_option, :endpoint)}
        result -> result
      end
    end
  end

  @doc """
  Starts a linked worker and initiates its connection. Returns as soon as
  the worker starts, before device discovery or tunnel setup completes.
  Every supervised restart initiates a fresh connection.

  Supply exactly one of `:device` (a `%Cordial.Device{}` or UDID) and `:udid`
  (a UDID). A UDID must be a non-empty UTF-8 string. A `nil` target option
  counts as absent.
  Accepts the options of `open/2` except `:supervisor`. Configuration errors
  raise before startup. For synchronous setup errors, use `open/2`.

      {:ok, pid} = Cordial.Lockdown.start_link(device: udid)
      :ok = Cordial.Lockdown.await_ready(pid)
  """
  @spec start_link(keyword()) :: GenServer.on_start()
  def start_link(opts) do
    cfg = linked_config!(opts)
    check_start(start_worker(fn -> cfg end, nil, nil))
  end

  @doc """
  Waits for the connection started by `start_link/1`. Returns `:ok` when
  ready or a `:closed` error if the worker has already stopped. A failed
  setup stops the worker normally. The configured setup timeout applies.
  """
  @spec await_ready(GenServer.server()) :: :ok | {:error, Error.t()}
  def await_ready(server) do
    with {:ok, pid} <- Worker.local_pid(server) do
      Worker.call(fn -> GenServer.call(pid, :await_ready, :infinity) end)
    end
  catch
    :exit, {:killed, _} -> {:error, Error.new(:closed)}
  end

  # ---------------------------------------------------------------------------
  # Protocol Client API
  # ---------------------------------------------------------------------------

  @doc """
  Sends a `QueryType` request to `lockdownd`.
  """
  @spec query_type(GenServer.server(), keyword()) :: {:ok, String.t()} | {:error, Error.t()}
  def query_type(server, opts \\ []) do
    deadline = Deadline.new(fetch_timeout!(opts))

    with {:ok, pid} <- Worker.local_pid(server) do
      Worker.call(fn -> LockdownConn.query_type(pid, Deadline.remaining(deadline)) end)
    end
  end

  @doc """
  Sends a `GetValue` request to `lockdownd`.

  ## Options

    * `:domain` — optional domain string (default `nil`).
    * `:key` — optional key string (default `nil`).
    * `:timeout` — call timeout in milliseconds or `:infinity` (default `5_000`).
  """
  @spec get_value(GenServer.server(), keyword()) :: {:ok, term()} | {:error, Error.t()}
  def get_value(server, opts \\ []) do
    opts = Options.validate!(opts, :get_value)
    deadline = Deadline.new(Keyword.get(opts, :timeout, @default_timeout))

    with {:ok, pid} <- Worker.local_pid(server) do
      value_opts = [
        domain: Keyword.get(opts, :domain),
        key: Keyword.get(opts, :key)
      ]

      Worker.call(fn ->
        LockdownConn.get_value(pid, value_opts, Deadline.remaining(deadline))
      end)
    end
  end

  @doc """
  Starts an authenticated `lockdownd` session, performing a mid-stream TLS
  upgrade when `lockdownd` returns `EnableSessionSSL: true`.

  If `:pair_record` is not given in `opts` or at connection startup, the pair
  record is fetched automatically from `usbmuxd` using the connected device's
  UDID. A missing or unusable UDID returns an `:invalid_udid` error before
  any pair record request.

  ## Options

    * `:pair_record` — explicit pair record map or `%Cordial.Transport.PairRecord{}`.
    * `:host_id` — optional `HostID` override.
    * `:system_buid` — optional `SystemBUID` override.
    * `:transport` — must match the connection if supplied.
    * `:endpoint` — must match the connection if supplied.
    * `:timeout` — timeout in milliseconds or `:infinity` (default `5_000`).
  """
  @spec start_session(GenServer.server(), keyword()) :: :ok | {:error, Error.t()}
  def start_session(server, opts \\ []) do
    opts = Options.validate!(opts, :start_session)
    deadline = Deadline.new(Keyword.get(opts, :timeout, @default_timeout))

    with {:ok, ctx} <- context(server, Deadline.remaining(deadline)),
         :ok <- Usbmux.validate_route!(ctx, opts),
         {:ok, pair_record} <- resolve_pair_record(ctx, opts, deadline),
         {:ok, host_id, system_buid} <- extract_session_ids(pair_record, opts) do
      Worker.call(fn ->
        LockdownConn.start_session(
          ctx.conn,
          host_id,
          system_buid,
          pair_record,
          Deadline.remaining(deadline)
        )
      end)
    end
  end

  @doc """
  Sends a `StopSession` request for the active session.
  """
  @spec stop_session(GenServer.server(), keyword()) :: :ok | {:error, Error.t()}
  def stop_session(server, opts \\ []) do
    deadline = Deadline.new(fetch_timeout!(opts))

    with {:ok, pid} <- Worker.local_pid(server) do
      Worker.call(fn -> LockdownConn.stop_session(pid, Deadline.remaining(deadline)) end)
    end
  end

  @doc """
  Requests `lockdownd` to start `service_name` on the device, returning
  `{:ok, %{port: port, ssl?: ssl?}}`. Requires an active session.
  """
  @spec start_service(GenServer.server(), String.t(), keyword()) ::
          {:ok, %{port: 1..65_535, ssl?: boolean()}} | {:error, Error.t()}
  def start_service(server, service_name, opts \\ [])

  def start_service(server, service_name, opts)
      when is_binary(service_name) and byte_size(service_name) > 0 do
    deadline = Deadline.new(fetch_timeout!(opts))

    with {:ok, pid} <- Worker.local_pid(server) do
      Worker.call(fn ->
        LockdownConn.start_service(pid, service_name, Deadline.remaining(deadline))
      end)
    end
  end

  @doc """
  Sends a `Pair` request to `lockdownd`.

  Expects `:pair_record` (a plist-encodable map) in `opts` or configured on the
  connection. Only public protocol fields are transmitted; private keys such as
  `HostPrivateKey` are always stripped before sending.
  """
  @spec pair(GenServer.server(), keyword()) :: {:ok, map()} | {:error, Error.t()}
  def pair(server, opts \\ []) do
    opts = Options.validate!(opts, :pair)
    deadline = Deadline.new(Keyword.get(opts, :timeout, @default_timeout))

    with {:ok, pid} <- Worker.local_pid(server),
         {:ok, wire_pair_record} <- wire_pair_record(pid, opts, deadline, false) do
      Worker.call(fn ->
        LockdownConn.pair(pid, wire_pair_record, Deadline.remaining(deadline))
      end)
    end
  end

  @doc """
  Sends a `ValidatePair` request to `lockdownd`.

  Uses `:pair_record` from `opts`, or the connection's cached pair record, or
  fetches the pair record from `usbmuxd` by UDID. Private keys such as
  `HostPrivateKey` are always stripped before sending.
  """
  @spec validate_pair(GenServer.server(), keyword()) :: :ok | {:error, Error.t()}
  def validate_pair(server, opts \\ []) do
    opts = Options.validate!(opts, :pair)
    deadline = Deadline.new(Keyword.get(opts, :timeout, @default_timeout))

    with {:ok, pid} <- Worker.local_pid(server),
         {:ok, wire_pair_record} <- wire_pair_record(pid, opts, deadline, true) do
      Worker.call(fn ->
        LockdownConn.validate_pair(
          pid,
          wire_pair_record,
          Deadline.remaining(deadline)
        )
      end)
    end
  end

  @doc """
  Sends an `Unpair` request to `lockdownd`.

  Uses `:pair_record` from `opts`, or the connection's cached pair record, or
  fetches the pair record from `usbmuxd` by UDID. Private keys such as
  `HostPrivateKey` are always stripped before sending.
  """
  @spec unpair(GenServer.server(), keyword()) :: :ok | {:error, Error.t()}
  def unpair(server, opts \\ []) do
    opts = Options.validate!(opts, :pair)
    deadline = Deadline.new(Keyword.get(opts, :timeout, @default_timeout))

    with {:ok, pid} <- Worker.local_pid(server),
         {:ok, wire_pair_record} <- wire_pair_record(pid, opts, deadline, true) do
      Worker.call(fn ->
        LockdownConn.unpair(pid, wire_pair_record, Deadline.remaining(deadline))
      end)
    end
  end

  @doc """
  Returns `:connecting` during setup, then the phase of the
  `lockdownd` connection (`:connected`, `:starting_session`, `:upgrading_tls`,
  `:session_active`, `:stopping`, or `:closed`).

  ## Options

    * `:timeout` — call timeout in milliseconds or `:infinity` (default `5_000`).
  """
  @spec phase(GenServer.server(), keyword()) ::
          {:ok, :connecting | Cordial.Machine.Lockdown.phase()}
          | {:error, Error.t()}
  def phase(server, opts \\ []) do
    deadline = Deadline.new(fetch_timeout!(opts))

    with {:ok, pid} <- Worker.local_pid(server) do
      Worker.call(fn -> LockdownConn.phase(pid, Deadline.remaining(deadline)) end)
    end
  end

  @doc """
  Stops the `Cordial.Lockdown` connection and closes its underlying socket.
  Idempotent if the local process has already stopped. A remote reference
  returns `{:error, %Cordial.Error{reason: :invalid_target}}`.
  """
  @spec stop(GenServer.server(), keyword() | timeout()) :: :ok | {:error, Error.t()}
  def stop(server, opts_or_timeout \\ @default_timeout) do
    timeout = resolve_stop_timeout(opts_or_timeout)

    case Worker.local_pid(server) do
      {:ok, pid} -> Worker.stop(pid, fn -> GenServer.stop(pid, :normal, timeout) end)
      {:error, %Error{reason: :closed}} -> :ok
      {:error, _} = error -> error
    end
  end

  defp resolve_stop_timeout(opts) when is_list(opts), do: fetch_timeout!(opts)
  defp resolve_stop_timeout(timeout), do: Options.timeout!(timeout)

  @doc false
  @spec context(GenServer.server(), timeout()) :: {:ok, context()} | {:error, Error.t()}
  def context(server, timeout \\ @default_timeout) do
    deadline = Deadline.new(timeout)

    with {:ok, pid} <- Worker.local_pid(server),
         {:ok, meta} <-
           Worker.call(fn -> LockdownConn.meta(pid, Deadline.remaining(deadline)) end) do
      {:ok, Map.put(meta, :conn, pid)}
    end
  end

  # ---------------------------------------------------------------------------
  # Setup & helpers
  # ---------------------------------------------------------------------------

  # The worker owns both sockets from creation. Initiate the first
  # connection in init, but never wait for a peer under the supervisor.
  @impl true
  def init({get_config, from, deadline}) do
    cfg = get_config.()

    opts =
      maybe_put_opt(
        [transport: cfg.transport, codec: cfg.codec],
        :max_frame_size,
        cfg.max_frame_size
      )

    # Keep the record in the redacted connection state even during setup.
    {record, cfg} = Map.pop!(cfg, :pair_record)
    {:ok, conn} = LockdownConn.init([{:meta, %{pair_record: record}} | opts])

    state = %{
      cfg: cfg,
      conn: conn,
      deadline: deadline,
      socket: nil,
      pending: nil,
      waiters: List.wrap(from),
      opener: from && Process.monitor(elem(from, 0)),
      watcher: watch_owner(from, cfg.owner)
    }

    # The driver enforces the platform's Unix path length limit. Return
    # :ignore on invalid input so a linked caller can raise safely.
    case start_socket(state) do
      :invalid_endpoint -> :ignore
      next -> {:ok, next}
    end
  end

  defp start_socket(%{cfg: cfg, deadline: deadline} = state) do
    timeout = Deadline.remaining(deadline)

    cond do
      timeout == 0 ->
        continue_setup(state, {:error, :timeout})

      cfg.transport == Socket ->
        case Socket.async_connect(cfg.endpoint, timeout) do
          {:error, :einval} when elem(cfg.endpoint, 0) == :local -> :invalid_endpoint
          {:pending, socket, ref} -> %{state | socket: socket, pending: ref}
          result -> continue_setup(state, result)
        end

      true ->
        continue_setup(state, :deferred)
    end
  end

  # A local socket can connect immediately. Defer even that first
  # synchronous usbmuxd exchange until the supervisor has its startup ack.
  defp continue_setup(state, result) do
    ref = make_ref()
    send(self(), {:setup, ref, result})
    %{state | pending: ref}
  end

  @impl true
  def handle_call(:await_ready, _, %LockdownConn{socket: nil} = conn),
    do: {:reply, {:error, Error.new(:closed)}, conn}

  def handle_call(:await_ready, _, %LockdownConn{} = conn), do: {:reply, :ok, conn}

  def handle_call(:meta, _, %LockdownConn{} = conn),
    do: {:reply, {:ok, route(conn)}, conn}

  def handle_call({:put_meta, _}, _, %LockdownConn{} = conn),
    do: {:reply, {:error, Error.new(:invalid_request, :put_meta)}, conn}

  def handle_call(:pair_record, _, %LockdownConn{} = conn),
    do: {:reply, {:ok, conn.meta.pair_record}, conn}

  def handle_call(:wire_pair_record, _, %LockdownConn{} = conn) do
    case conn.meta.pair_record do
      nil -> {:reply, {:missing, route(conn)}, conn}
      record -> {:reply, sanitize_wire_pair_record(record), conn}
    end
  end

  def handle_call(request, from, %LockdownConn{} = conn),
    do: LockdownConn.handle_call(request, from, conn)

  def handle_call(:await_ready, from, state),
    do: {:noreply, %{state | waiters: [from | state.waiters]}}

  def handle_call(:phase, _, state), do: {:reply, {:ok, :connecting}, state}

  def handle_call(_, _, state),
    do: {:reply, {:error, Error.new(:invalid_state, :connecting)}, state}

  @impl true
  def handle_info(msg, %LockdownConn{machine: %{pending: {_, {:start_session, record}}}} = conn) do
    msg |> LockdownConn.handle_info(conn) |> cache_authenticated_record(record)
  end

  def handle_info(msg, %LockdownConn{} = conn), do: LockdownConn.handle_info(msg, conn)

  def handle_info(
        {:inet_async, port, ref, result},
        %{socket: %Socket{socket: port}, pending: ref} = state
      )
      when is_integer(ref) do
    connected(if(result == :ok, do: {:ok, state.socket}, else: result), %{state | pending: nil})
  end

  def handle_info({:setup, ref, result}, %{pending: ref} = state) when is_reference(ref),
    do: connected(result, %{state | pending: nil})

  def handle_info({:DOWN, ref, :process, _, _}, %{opener: ref} = state) when is_reference(ref),
    do: {:stop, :normal, state}

  def handle_info(_, state), do: {:noreply, state}

  defp connected(:deferred, %{cfg: cfg} = state) do
    connected(cfg.transport.connect(cfg.endpoint, Deadline.remaining(state.deadline)), state)
  end

  defp connected({:error, reason}, state), do: fail(state, reason)

  defp connected({:ok, socket}, %{cfg: cfg} = state) do
    state = %{state | socket: socket}

    case Usbmux.lockdown_request(cfg, socket, state.deadline) do
      {:ok, device} ->
        :ok = cfg.transport.close(socket)
        next = %{state | cfg: %{cfg | target: device}, socket: nil}

        case start_socket(next) do
          :invalid_endpoint -> fail(next, :einval)
          pending -> {:noreply, pending}
        end

      :ok ->
        activate(state)

      {:error, reason} ->
        fail(state, reason)
    end
  end

  defp route(conn), do: Map.take(conn.meta, [:device, :endpoint, :transport])

  defp activate(%{cfg: cfg} = state) do
    meta =
      Map.merge(state.conn.meta, %{
        device: cfg.target,
        endpoint: cfg.endpoint,
        transport: cfg.transport
      })

    case LockdownConn.attach_socket(%{state.conn | meta: meta}, state.socket) do
      {:ok, conn} ->
        ready(state, conn)

      {:error, error, _closed} ->
        fail(%{state | socket: nil}, error)
    end
  end

  defp ready(state, conn) do
    cond do
      Deadline.remaining(state.deadline) == 0 ->
        fail(state, :timeout)

      state.opener != nil and not Process.demonitor(state.opener, [:flush, :info]) ->
        {:stop, :normal, state}

      true ->
        if state.watcher, do: send(state.watcher, :ready)
        Enum.each(state.waiters, &GenServer.reply(&1, :ok))
        {:noreply, conn}
    end
  end

  defp fail(state, reason) do
    error =
      if Deadline.remaining(state.deadline) == 0,
        do: Error.new(:timeout),
        else: Error.from_reason(reason)

    Enum.each(state.waiters, &GenServer.reply(&1, {:error, error}))
    {:stop, :normal, state}
  end

  # Both setup and active requests can contain private pairing material.
  @impl true
  def format_status(status) do
    phase =
      case status.state do
        %LockdownConn{machine: machine} -> machine.phase
        _ -> :connecting
      end

    status
    |> Map.put(:state, %{phase: phase})
    |> Map.replace(:message, :redacted)
    |> Map.replace(:log, [])
    |> redact_reason()
  end

  # Only the GenServer status reason is under our control. OTP can log
  # the original exception and stack trace separately.
  defp redact_reason(%{reason: reason} = status) when not is_atom(reason) do
    %{status | reason: :redacted}
  end

  defp redact_reason(status) do
    status
  end

  @impl true
  def handle_continue({:upgrade_tls, record} = action, conn) do
    action |> LockdownConn.handle_continue(conn) |> cache_authenticated_record(record)
  end

  def handle_continue(action, conn), do: LockdownConn.handle_continue(action, conn)

  # Update the cache before processing the next call. A queued StopSession
  # can move directly from authentication to :stopping in the same step.
  defp cache_authenticated_record({:noreply, %{machine: %{phase: phase}} = conn}, record)
       when phase in [:session_active, :stopping] do
    {:noreply, put_in(conn.meta.pair_record, record)}
  end

  defp cache_authenticated_record(result, _record), do: result

  @impl true
  def terminate(reason, %LockdownConn{} = conn), do: LockdownConn.terminate(reason, conn)

  def terminate(_, state) do
    if state.socket, do: state.cfg.transport.close(state.socket)
    :ok
  end

  # The worker can block in a synchronous usbmuxd receive or a TLS
  # handshake. Extend the owner watcher to cover the opener until ready.
  defp watch_owner(nil, nil), do: nil

  defp watch_owner(from, owner) do
    conn = self()

    spawn(fn ->
      opener_ref = if from, do: Process.monitor(elem(from, 0))
      owner_ref = if owner, do: Process.monitor(owner)
      watch(conn, Process.monitor(conn), opener_ref, owner_ref)
    end)
  end

  defp watch(conn, conn_ref, opener_ref, owner_ref) do
    receive do
      {:DOWN, ^conn_ref, :process, _, _} ->
        :ok

      {:DOWN, _, :process, _, _} ->
        stop_owned(conn)

      :ready ->
        if opener_ref, do: Process.demonitor(opener_ref, [:flush])
        if owner_ref, do: watch(conn, conn_ref, nil, owner_ref)
    end
  end

  defp stop_owned(conn) do
    Worker.stop_or_kill(conn, fn -> GenServer.stop(conn, :normal, @stop_conn_timeout) end)
  end

  defp linked_config!(opts) do
    opts = Options.validate!(opts, :start_link)

    case {opts[:device], opts[:udid]} do
      {nil, nil} -> Options.invalid!(:device)
      {nil, udid} -> config!(udid, opts)
      {device, nil} -> config!(device, opts)
      _ -> raise ArgumentError, "supply only one of :device and :udid"
    end
  end

  defp config!(target, opts) do
    opts = Usbmux.bind_route!(target, opts)
    endpoint = Keyword.get(opts, :endpoint, Socket.default_endpoint())
    transport = Keyword.get(opts, :transport, Socket)
    codec = Keyword.get(opts, :codec, Length)
    max_frame_size = Keyword.get(opts, :max_frame_size)
    owner = Keyword.get(opts, :owner)
    name = Keyword.get(opts, :name)

    unless is_binary(target) or match?(%Device{id: id} when is_integer(id) and id >= 0, target),
      do: raise(ArgumentError, "invalid target")

    Options.validate_endpoint!(opts)

    %{
      target: target,
      name: name,
      endpoint: endpoint,
      transport: transport,
      codec: codec,
      pair_record: Keyword.get(opts, :pair_record),
      timeout: Keyword.get(opts, :timeout, @default_timeout),
      max_frame_size: max_frame_size,
      owner: owner
    }
  end

  @doc false
  def resolve_pair_record(ctx, opts, deadline) do
    case Keyword.get(opts, :pair_record) do
      nil -> cached_pair_record(ctx, deadline)
      explicit -> {:ok, explicit}
    end
  end

  defp cached_pair_record(ctx, deadline) do
    case Worker.call(fn ->
           GenServer.call(ctx.conn, :pair_record, Deadline.remaining(deadline))
         end) do
      {:ok, nil} -> fetch_pair_record(ctx, deadline)
      result -> result
    end
  end

  # Filter cached credentials inside the worker. Only a cache miss needs a route.
  defp wire_pair_record(pid, opts, deadline, fetch_if_missing?) do
    case Keyword.get(opts, :pair_record) do
      nil -> cached_wire_pair_record(pid, deadline, fetch_if_missing?)
      explicit -> sanitize_wire_pair_record(explicit)
    end
  end

  defp cached_wire_pair_record(pid, deadline, fetch_if_missing?) do
    case Worker.call(fn ->
           GenServer.call(pid, :wire_pair_record, Deadline.remaining(deadline))
         end) do
      {:missing, route} when fetch_if_missing? ->
        with {:ok, record} <- fetch_pair_record(route, deadline),
             do: sanitize_wire_pair_record(record)

      {:missing, _} ->
        {:error, Error.new(:invalid_option, {:pair_record, nil})}

      result ->
        result
    end
  end

  defp fetch_pair_record(ctx, deadline) do
    udid = ctx.device.udid

    if is_binary(udid) and udid != "" and String.valid?(udid) and
         not String.match?(udid, ~r/[\s\p{C}]/u) do
      Usbmux.read_pair_record(udid,
        endpoint: ctx.endpoint,
        transport: ctx.transport,
        timeout: Deadline.remaining(deadline)
      )
    else
      {:error, Error.new(:invalid_udid)}
    end
  end

  defp extract_session_ids(%PairRecord{host_id: pr_host, system_buid: pr_buid}, opts) do
    host_id = Keyword.get(opts, :host_id, pr_host)
    system_buid = Keyword.get(opts, :system_buid, pr_buid)
    validate_session_ids(host_id, system_buid)
  end

  defp extract_session_ids(map, opts) when is_map(map) and not is_struct(map) do
    host_id = Keyword.get(opts, :host_id, Map.get(map, "HostID"))
    system_buid = Keyword.get(opts, :system_buid, Map.get(map, "SystemBUID"))
    validate_session_ids(host_id, system_buid)
  end

  defp extract_session_ids(_invalid, _opts) do
    {:error, Error.new(:invalid_pair_record, :expected_map)}
  end

  defp validate_session_ids(host_id, system_buid) do
    cond do
      not is_binary(host_id) or byte_size(host_id) == 0 ->
        {:error, Error.new(:invalid_pair_record, {:missing_field, "HostID"})}

      not is_binary(system_buid) or byte_size(system_buid) == 0 ->
        {:error, Error.new(:invalid_pair_record, {:missing_field, "SystemBUID"})}

      true ->
        {:ok, host_id, system_buid}
    end
  end

  defp sanitize_wire_pair_record(map) when is_map(map) and not is_struct(map) do
    wire = Map.take(map, @wire_pair_record_fields)

    if map_size(wire) > 0 do
      {:ok, wire}
    else
      {:error, Error.new(:invalid_pair_record, :missing_wire_fields)}
    end
  end

  defp sanitize_wire_pair_record(_other) do
    {:error, Error.new(:invalid_pair_record, :expected_map)}
  end

  defp fetch_timeout!(opts), do: Options.fetch_timeout!(opts, @default_timeout)

  defp maybe_put_opt(opts, _key, nil), do: opts
  defp maybe_put_opt(opts, key, val), do: Keyword.put(opts, key, val)
end

defimpl Inspect, for: Cordial.Server.LockdownConn do
  use Cordial.Boundary, classify_to: Cordial

  # This covers standalone connections too. Their metadata, pending and
  # queued requests can all carry credentials.
  def inspect(conn, _opts), do: "#Cordial.Server.LockdownConn<#{conn.machine.phase}>"
end
