defmodule Cordial.Lockdown do
  @moduledoc """
  Stateful `lockdownd` client wrapping `Cordial.Server.LockdownConn`.

  Manages connecting to `lockdownd` (port `62078`) over `usbmuxd`, request
  serialization, `StartSession`, mid-stream TLS upgrade, `StartService`,
  pairing (`Pair`, `ValidatePair`, `Unpair`), and `StopSession`.

  Prefer `open/2` for dynamic connections — it starts an unlinked `:temporary`
  worker under `Cordial.WorkerSupervisor` (or a custom `supervisor:`). Use
  `start_link/1` when placing a `Cordial.Lockdown` connection directly inside
  your own supervision tree.
  """

  use GenServer, restart: :temporary

  alias Cordial.{Channel, Device, Error, Usbmux}
  alias Cordial.Codec.Length, as: LengthCodec
  alias Cordial.Server.LockdownConn
  alias Cordial.Transport.{PairRecord, Socket}

  @lockdown_port 62_078
  @default_timeout 5_000
  @stop_conn_timeout 1_000
  @connect_call_grace_ms 250
  @max_u32 0xFFFF_FFFF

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
          transport: module(),
          pair_record: map() | PairRecord.t() | nil
        }

  @type connect_task :: %{
          pid: pid(),
          ref: reference(),
          from: GenServer.from(),
          deadline: :infinity | integer()
        }

  @type t :: %__MODULE__{
          conn: pid() | nil,
          device: Device.t() | nil,
          endpoint: Cordial.Transport.endpoint() | nil,
          transport: module() | nil,
          pair_record: map() | PairRecord.t() | nil,
          owner_mon: reference() | nil,
          connect_mon: reference() | nil,
          connect_task: connect_task() | nil,
          init_cfg: map() | nil
        }

  defstruct [
    :conn,
    :device,
    :endpoint,
    :transport,
    :pair_record,
    :owner_mon,
    :connect_mon,
    :connect_task,
    :init_cfg
  ]

  @doc """
  Returns a `:temporary` supervisor child specification for `Cordial.Lockdown`.
  """
  @spec child_spec(keyword()) :: Supervisor.child_spec()
  def child_spec(opts) when is_list(opts) do
    %{
      id: Keyword.get(opts, :name, __MODULE__),
      start: {__MODULE__, :start_link, [opts]},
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

  Worker startup inside the supervisor performs no I/O so slow or stalled
  endpoints never block unrelated `open/2` calls.

  ## Options

    * `:endpoint` — `usbmuxd` endpoint (default `{:local, "/var/run/usbmuxd"}`).
    * `:pair_record` — optional pair record map or `%Cordial.Transport.PairRecord{}`.
    * `:supervisor` — `DynamicSupervisor` name or pid (default `Cordial.WorkerSupervisor`).
    * `:timeout` — connect/setup timeout in milliseconds or `:infinity` (default `5_000`).
    * `:name` — optional `GenServer` registration name.
    * `:max_frame_size` — optional maximum `lockdownd` frame size in bytes.
    * `:transport` — optional `Cordial.Transport` module (default `Cordial.Transport.Socket`).
    * `:codec` — optional `Cordial.Codec` module (default `Cordial.Codec.Length`).
  """
  @spec open(Device.t() | String.t(), keyword()) :: {:ok, pid()} | {:error, Error.t()}
  def open(target, opts \\ [])

  def open(target, opts) when is_list(opts) do
    if Keyword.keyword?(opts) do
      open_with_keyword_opts(target, opts)
    else
      {:error, Error.new(:invalid_option, opts)}
    end
  end

  def open(_target, opts) do
    {:error, Error.new(:invalid_option, opts)}
  end

  defp open_with_keyword_opts(target, opts) do
    supervisor = Keyword.get(opts, :supervisor, Cordial.WorkerSupervisor)

    child_opts =
      opts
      |> Keyword.delete(:supervisor)
      |> Keyword.put(:device, target)
      |> Keyword.put(:lazy, true)
      |> Keyword.put(:connect_caller, self())

    with {:ok, cfg} <- parse_init_opts(child_opts),
         deadline = Usbmux.make_deadline(cfg.timeout),
         {:ok, pid} <- start_worker(supervisor, child_opts) do
      finalize_open(pid, deadline)
    end
  end

  defp finalize_open(pid, deadline) do
    case await_connect(pid, deadline) do
      :ok ->
        {:ok, pid}

      {:error, %Error{reason: :timeout} = err} ->
        kill_stalled_worker(pid)
        {:error, err}

      {:error, err} ->
        stop(pid, @stop_conn_timeout)
        {:error, err}
    end
  end

  @doc """
  Starts a linked `Cordial.Lockdown` process suitable for placement directly
  under a caller's supervision tree.

  Connects synchronously during startup so connection failures are reported
  directly as `{:error, %Cordial.Error{}}`. Prefer `open/2` for dynamic
  connections under a shared `DynamicSupervisor`.

  Requires `:device` (a `%Cordial.Device{}` or UDID string; `:udid` is also
  accepted as an alias). Supports the same options as `open/2` (except
  `:supervisor`).
  """
  @spec start_link(keyword()) :: GenServer.on_start()
  def start_link(opts) when is_list(opts) do
    with {:ok, cfg} <- parse_init_opts(opts) do
      start_opts =
        []
        |> maybe_put_opt(:name, Keyword.get(opts, :name))
        |> maybe_put_opt(:timeout, start_link_timeout(cfg))

      case GenServer.start_link(__MODULE__, opts, start_opts) do
        {:error, :timeout} -> {:error, Error.new(:timeout)}
        other -> other
      end
    end
  end

  def start_link(invalid) do
    {:error, Error.new(:invalid_option, invalid)}
  end

  # ---------------------------------------------------------------------------
  # Protocol Client API
  # ---------------------------------------------------------------------------

  @doc """
  Sends a `QueryType` request to `lockdownd`.
  """
  @spec query_type(GenServer.server(), keyword()) :: {:ok, String.t()} | {:error, Error.t()}
  def query_type(server, opts \\ []) when is_list(opts) do
    with {:ok, timeout} <- extract_timeout(opts),
         deadline = Usbmux.make_deadline(timeout),
         {:ok, ctx} <- context(server, Usbmux.remaining_timeout(deadline)) do
      safe_call(fn -> LockdownConn.query_type(ctx.conn, Usbmux.remaining_timeout(deadline)) end)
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
  def get_value(server, opts \\ []) when is_list(opts) do
    with {:ok, timeout} <- extract_timeout(opts),
         deadline = Usbmux.make_deadline(timeout),
         {:ok, ctx} <- context(server, Usbmux.remaining_timeout(deadline)) do
      value_opts = [
        domain: Keyword.get(opts, :domain),
        key: Keyword.get(opts, :key)
      ]

      safe_call(fn ->
        LockdownConn.get_value(ctx.conn, value_opts, Usbmux.remaining_timeout(deadline))
      end)
    end
  end

  @doc """
  Starts an authenticated `lockdownd` session, performing a mid-stream TLS
  upgrade when `lockdownd` returns `EnableSessionSSL: true`.

  If `:pair_record` is not given in `opts` or at connection startup, the pair
  record is fetched automatically from `usbmuxd` using the connected device's
  UDID.

  ## Options

    * `:pair_record` — explicit pair record map or `%Cordial.Transport.PairRecord{}`.
    * `:host_id` — optional `HostID` override.
    * `:system_buid` — optional `SystemBUID` override.
    * `:endpoint` — optional `usbmuxd` endpoint override when fetching the pair record.
    * `:timeout` — timeout in milliseconds or `:infinity` (default `5_000`).
  """
  @spec start_session(GenServer.server(), keyword()) :: :ok | {:error, Error.t()}
  def start_session(server, opts \\ []) when is_list(opts) do
    with {:ok, timeout} <- extract_timeout(opts),
         deadline = Usbmux.make_deadline(timeout),
         {:ok, ctx} <- context(server, Usbmux.remaining_timeout(deadline)),
         {:ok, pair_record} <- resolve_pair_record(ctx, opts, deadline, true),
         {:ok, host_id, system_buid} <- extract_session_ids(pair_record, opts),
         :ok <-
           safe_call(fn ->
             LockdownConn.start_session(
               ctx.conn,
               host_id,
               system_buid,
               pair_record,
               Usbmux.remaining_timeout(deadline)
             )
           end) do
      put_pair_record(server, pair_record)
      :ok
    end
  end

  @doc """
  Sends a `StopSession` request for the active session.
  """
  @spec stop_session(GenServer.server(), keyword()) :: :ok | {:error, Error.t()}
  def stop_session(server, opts \\ []) when is_list(opts) do
    with {:ok, timeout} <- extract_timeout(opts),
         deadline = Usbmux.make_deadline(timeout),
         {:ok, ctx} <- context(server, Usbmux.remaining_timeout(deadline)) do
      safe_call(fn -> LockdownConn.stop_session(ctx.conn, Usbmux.remaining_timeout(deadline)) end)
    end
  end

  @doc """
  Requests `lockdownd` to start `service_name` on the device, returning
  `{:ok, %{port: port, ssl?: ssl?}}`. Requires an active session.
  """
  @spec start_service(GenServer.server(), String.t(), keyword()) ::
          {:ok, %{port: :inet.port_number(), ssl?: boolean()}} | {:error, Error.t()}
  def start_service(server, service_name, opts \\ [])

  def start_service(server, service_name, opts)
      when is_binary(service_name) and byte_size(service_name) > 0 and is_list(opts) do
    with {:ok, timeout} <- extract_timeout(opts),
         deadline = Usbmux.make_deadline(timeout),
         {:ok, ctx} <- context(server, Usbmux.remaining_timeout(deadline)) do
      safe_call(fn ->
        LockdownConn.start_service(ctx.conn, service_name, Usbmux.remaining_timeout(deadline))
      end)
    end
  end

  def start_service(_server, service_name, opts) when is_list(opts) do
    {:error, Error.new(:invalid_argument, {:service_name, service_name})}
  end

  def start_service(_server, _service_name, opts) do
    {:error, Error.new(:invalid_option, opts)}
  end

  @doc """
  Sends a `Pair` request to `lockdownd`.

  Expects `:pair_record` (a plist-encodable map) in `opts` or configured on the
  connection. Only public protocol fields are transmitted; private keys such as
  `HostPrivateKey` are always stripped before sending.
  """
  @spec pair(GenServer.server(), keyword()) :: {:ok, map()} | {:error, Error.t()}
  def pair(server, opts \\ []) when is_list(opts) do
    with {:ok, timeout} <- extract_timeout(opts),
         deadline = Usbmux.make_deadline(timeout),
         {:ok, ctx} <- context(server, Usbmux.remaining_timeout(deadline)),
         {:ok, pair_record} <- resolve_pair_record(ctx, opts, deadline, false),
         {:ok, wire_pair_record} <- sanitize_wire_pair_record(pair_record) do
      safe_call(fn ->
        LockdownConn.pair(ctx.conn, wire_pair_record, Usbmux.remaining_timeout(deadline))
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
  def validate_pair(server, opts \\ []) when is_list(opts) do
    with {:ok, timeout} <- extract_timeout(opts),
         deadline = Usbmux.make_deadline(timeout),
         {:ok, ctx} <- context(server, Usbmux.remaining_timeout(deadline)),
         {:ok, pair_record} <- resolve_pair_record(ctx, opts, deadline, true),
         {:ok, wire_pair_record} <- sanitize_wire_pair_record(pair_record) do
      safe_call(fn ->
        LockdownConn.validate_pair(
          ctx.conn,
          wire_pair_record,
          Usbmux.remaining_timeout(deadline)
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
  def unpair(server, opts \\ []) when is_list(opts) do
    with {:ok, timeout} <- extract_timeout(opts),
         deadline = Usbmux.make_deadline(timeout),
         {:ok, ctx} <- context(server, Usbmux.remaining_timeout(deadline)),
         {:ok, pair_record} <- resolve_pair_record(ctx, opts, deadline, true),
         {:ok, wire_pair_record} <- sanitize_wire_pair_record(pair_record) do
      safe_call(fn ->
        LockdownConn.unpair(ctx.conn, wire_pair_record, Usbmux.remaining_timeout(deadline))
      end)
    end
  end

  @doc """
  Returns the current `Cordial.Machine.Lockdown` phase of the underlying
  `lockdownd` connection (`:connected`, `:starting_session`, `:upgrading_tls`,
  `:session_active`, `:stopping`, or `:closed`).

  ## Options

    * `:timeout` — call timeout in milliseconds or `:infinity` (default `5_000`).
  """
  @spec phase(GenServer.server(), keyword()) ::
          {:ok, Cordial.Machine.Lockdown.phase()} | {:error, Error.t()}
  def phase(server, opts \\ []) when is_list(opts) do
    with {:ok, timeout} <- extract_timeout(opts),
         deadline = Usbmux.make_deadline(timeout),
         {:ok, ctx} <- context(server, Usbmux.remaining_timeout(deadline)) do
      safe_call(fn -> LockdownConn.phase(ctx.conn, Usbmux.remaining_timeout(deadline)) end)
    end
  end

  @doc """
  Stops the `Cordial.Lockdown` connection and closes its underlying socket.
  Idempotent if the process has already stopped.
  """
  @spec stop(GenServer.server(), keyword() | timeout()) :: :ok
  def stop(server, opts_or_timeout \\ @default_timeout) do
    timeout = resolve_stop_timeout(opts_or_timeout)
    stop_server(server, timeout)
  end

  defp resolve_stop_timeout(opts) when is_list(opts) do
    case extract_timeout(opts) do
      {:ok, t} -> t
      {:error, _} -> @default_timeout
    end
  end

  defp resolve_stop_timeout(t) when t == :infinity or (is_integer(t) and t >= 0), do: t
  defp resolve_stop_timeout(_other), do: @default_timeout

  defp stop_server({name, target_node} = server, timeout)
       when is_atom(name) and is_atom(target_node) and target_node != node() do
    if Node.alive?(), do: do_stop(server, timeout), else: :ok
  end

  defp stop_server(server, timeout), do: do_stop(server, timeout)

  defp do_stop(server, timeout) do
    GenServer.stop(server, :normal, timeout)
  catch
    :exit, {:noproc, _} -> :ok
    :exit, {:normal, _} -> :ok
    :exit, {:shutdown, _} -> :ok
    :exit, {{:shutdown, _}, _} -> :ok
    :exit, {{:nodedown, _}, _} -> :ok
  end

  @doc false
  @spec context(GenServer.server(), timeout()) :: {:ok, context()} | {:error, Error.t()}
  def context(server, timeout \\ @default_timeout) do
    safe_call(fn -> GenServer.call(server, :context, timeout) end)
  end

  # ---------------------------------------------------------------------------
  # GenServer callbacks
  # ---------------------------------------------------------------------------

  @impl GenServer
  def init(opts) when is_list(opts) do
    Process.flag(:trap_exit, true)

    with {:ok, cfg} <- parse_init_opts(opts) do
      init_with_cfg(cfg)
    end
  end

  def init(invalid) do
    {:error, Error.new(:invalid_option, invalid)}
  end

  defp init_with_cfg(cfg) do
    owner_mon = if is_pid(cfg.owner), do: Process.monitor(cfg.owner), else: nil

    connect_mon =
      if cfg.lazy and is_pid(cfg.connect_caller),
        do: Process.monitor(cfg.connect_caller),
        else: nil

    state = %__MODULE__{
      endpoint: cfg.endpoint,
      transport: cfg.transport,
      pair_record: cfg.pair_record,
      owner_mon: owner_mon,
      connect_mon: connect_mon,
      init_cfg: cfg
    }

    if cfg.lazy do
      {:ok, state}
    else
      eager_connect_init(state, cfg)
    end
  end

  defp eager_connect_init(state, cfg) do
    deadline = Usbmux.make_deadline(cfg.timeout)

    case connect_with_cfg(cfg, deadline) do
      {:ok, conn_pid, device} ->
        {:ok, %{state | conn: conn_pid, device: device, init_cfg: nil}}

      {:error, err} ->
        demonitor_ref(state.owner_mon)
        {:error, err}
    end
  end

  @impl GenServer
  def handle_call(
        {:connect, deadline},
        from,
        %__MODULE__{conn: nil, init_cfg: cfg, connect_task: nil} = state
      )
      when cfg != nil do
    connect_mon = state.connect_mon || Process.monitor(elem(from, 0))
    connect_task = start_connect_task(cfg, deadline, from)

    {:noreply, %{state | connect_mon: connect_mon, connect_task: connect_task}}
  end

  def handle_call(
        {:connect, _deadline},
        _from,
        %__MODULE__{conn: nil, connect_task: task} = state
      )
      when task != nil do
    {:reply, {:error, Error.new(:invalid_state, :connecting)}, state}
  end

  def handle_call({:connect, _deadline}, _from, %__MODULE__{conn: conn_pid} = state)
      when is_pid(conn_pid) do
    {:reply, :ok, state}
  end

  def handle_call(:context, _from, %__MODULE__{conn: nil} = state) do
    {:reply, {:error, Error.new(:closed)}, state}
  end

  def handle_call(:context, _from, %__MODULE__{} = state) do
    ctx = %{
      conn: state.conn,
      device: state.device,
      endpoint: state.endpoint,
      transport: state.transport,
      pair_record: state.pair_record
    }

    {:reply, {:ok, ctx}, state}
  end

  def handle_call({:put_pair_record, pair_record}, _from, state) do
    {:reply, :ok, %{state | pair_record: pair_record}}
  end

  @impl GenServer
  def handle_info(
        {:connect_result, ref, {:ok, sock, device}},
        %__MODULE__{connect_task: %{ref: ref, from: from, deadline: deadline}, init_cfg: cfg} =
          state
      ) do
    if connect_caller_alive?(state.connect_mon) do
      case start_and_attach_conn(cfg, sock, deadline) do
        {:ok, conn_pid} ->
          next_state = %{
            state
            | conn: conn_pid,
              device: device,
              connect_mon: nil,
              connect_task: nil,
              init_cfg: nil
          }

          GenServer.reply(from, :ok)
          {:noreply, next_state}

        {:error, err} ->
          demonitor_ref(state.owner_mon)
          GenServer.reply(from, {:error, err})

          {:stop, :normal,
           %{state | connect_mon: nil, owner_mon: nil, connect_task: nil, init_cfg: nil}}
      end
    else
      :ok = cfg.transport.close(sock)
      demonitor_ref(state.owner_mon)
      GenServer.reply(from, {:error, Error.new(:closed)})

      {:stop, :normal,
       %{state | connect_mon: nil, owner_mon: nil, connect_task: nil, init_cfg: nil}}
    end
  end

  def handle_info(
        {:connect_result, ref, {:error, err}},
        %__MODULE__{connect_task: %{ref: ref, from: from}} = state
      ) do
    demonitor_ref(state.connect_mon)
    demonitor_ref(state.owner_mon)
    GenServer.reply(from, {:error, err})

    {:stop, :normal,
     %{state | connect_mon: nil, owner_mon: nil, connect_task: nil, init_cfg: nil}}
  end

  def handle_info(
        {:EXIT, helper_pid, reason},
        %__MODULE__{connect_task: %{pid: helper_pid, from: from}} = state
      ) do
    demonitor_ref(state.connect_mon)
    demonitor_ref(state.owner_mon)
    GenServer.reply(from, {:error, normalize_error(reason)})

    {:stop, :normal,
     %{state | connect_mon: nil, owner_mon: nil, connect_task: nil, init_cfg: nil}}
  end

  def handle_info({:EXIT, conn_pid, reason}, %__MODULE__{conn: conn_pid} = state) do
    {:stop, reason, %{state | conn: nil}}
  end

  def handle_info(
        {:DOWN, owner_mon, :process, _pid, _reason},
        %__MODULE__{owner_mon: owner_mon} = state
      ) do
    {:stop, :normal, %{state | owner_mon: nil}}
  end

  def handle_info(
        {:DOWN, connect_mon, :process, _pid, _reason},
        %__MODULE__{connect_mon: connect_mon, conn: nil} = state
      ) do
    {:stop, :normal, %{state | connect_mon: nil}}
  end

  def handle_info(_msg, state) do
    {:noreply, state}
  end

  @impl GenServer
  def terminate(_reason, %__MODULE__{conn: conn_pid} = state) do
    demonitor_ref(state.owner_mon)
    demonitor_ref(state.connect_mon)
    cancel_connect_task(state.connect_task, state.transport)

    if is_pid(conn_pid) do
      stop_conn(conn_pid)
    end

    :ok
  end

  # ---------------------------------------------------------------------------
  # Setup & helpers
  # ---------------------------------------------------------------------------

  defp start_worker(supervisor, child_opts) do
    spec = %{
      id: __MODULE__,
      start: {__MODULE__, :start_link, [child_opts]},
      restart: :temporary
    }

    try do
      case DynamicSupervisor.start_child(supervisor, spec) do
        {:ok, pid} -> {:ok, pid}
        {:ok, pid, _info} -> {:ok, pid}
        {:error, %Error{} = err} -> {:error, err}
        {:error, {:already_started, pid}} -> {:error, Error.new(:already_started, pid)}
        {:error, reason} -> {:error, Error.new(:transport_error, reason)}
      end
    catch
      :exit, {:noproc, _} -> {:error, Error.new(:invalid_option, {:supervisor, supervisor})}
      :exit, {:timeout, _} -> {:error, Error.new(:timeout)}
      :exit, {{:nodedown, _}, _} -> {:error, Error.new(:closed)}
    end
  end

  defp start_link_timeout(%{lazy: true}), do: nil
  defp start_link_timeout(%{timeout: :infinity}), do: :infinity
  defp start_link_timeout(%{timeout: ms}), do: ms + @connect_call_grace_ms

  defp await_connect(pid, deadline) do
    call_timeout =
      case Usbmux.remaining_timeout(deadline) do
        :infinity -> :infinity
        ms -> ms + @connect_call_grace_ms
      end

    safe_call(fn -> GenServer.call(pid, {:connect, deadline}, call_timeout) end)
  end

  defp kill_stalled_worker(pid) when is_pid(pid) do
    if Process.alive?(pid) do
      Process.exit(pid, :kill)
    end

    :ok
  end

  defp connect_with_cfg(cfg, deadline) do
    with {:ok, sock, device} <- open_lockdown_socket(cfg, deadline),
         {:ok, conn_pid} <- start_and_attach_conn(cfg, sock, deadline) do
      {:ok, conn_pid, device}
    end
  end

  defp open_lockdown_socket(cfg, deadline) do
    with {:ok, %Device{} = device} <-
           Usbmux.resolve_device(
             cfg.target,
             endpoint: cfg.endpoint,
             transport: cfg.transport,
             timeout: Usbmux.remaining_timeout(deadline)
           ),
         {:ok, %Channel{socket: sock}} <-
           Usbmux.connect(
             device,
             @lockdown_port,
             endpoint: cfg.endpoint,
             transport: cfg.transport,
             timeout: Usbmux.remaining_timeout(deadline)
           ) do
      {:ok, sock, device}
    end
  end

  defp start_connect_task(cfg, deadline, from) do
    worker = self()
    ref = make_ref()

    pid =
      spawn_link(fn ->
        send(worker, {:connect_result, ref, open_and_transfer_socket(cfg, deadline, worker)})
      end)

    %{pid: pid, ref: ref, from: from, deadline: deadline}
  end

  defp open_and_transfer_socket(cfg, deadline, worker) do
    with {:ok, sock, device} <- open_lockdown_socket(cfg, deadline) do
      case cfg.transport.controlling_process(sock, worker) do
        :ok ->
          {:ok, sock, device}

        {:error, reason} ->
          :ok = cfg.transport.close(sock)
          {:error, normalize_error(reason)}
      end
    end
  end

  defp cancel_connect_task(nil, _transport), do: :ok

  defp cancel_connect_task(%{pid: helper_pid, ref: ref, from: from}, transport) do
    mon = Process.monitor(helper_pid)
    Process.exit(helper_pid, :kill)

    receive do
      {:DOWN, ^mon, :process, ^helper_pid, _reason} -> :ok
    end

    flush_connect_result(ref, transport)
    GenServer.reply(from, {:error, Error.new(:closed)})
    :ok
  end

  defp flush_connect_result(ref, transport) do
    receive do
      {:connect_result, ^ref, {:ok, sock, _device}} ->
        :ok = transport.close(sock)

      {:connect_result, ^ref, _other} ->
        :ok
    after
      0 -> :ok
    end
  end

  defp connect_caller_alive?(ref) when is_reference(ref) do
    Process.demonitor(ref, [:flush, :info])
  end

  defp connect_caller_alive?(_), do: true

  defp parse_init_opts(opts) do
    if Keyword.keyword?(opts) do
      validate_init_opts(opts)
    else
      {:error, Error.new(:invalid_option, opts)}
    end
  end

  defp validate_init_opts(opts) do
    target = Keyword.get(opts, :device) || Keyword.get(opts, :udid)
    endpoint = Keyword.get(opts, :endpoint, Socket.default_endpoint())
    transport = Keyword.get(opts, :transport, Socket)
    codec = Keyword.get(opts, :codec, LengthCodec)
    pair_record = Keyword.get(opts, :pair_record)
    timeout = Keyword.get(opts, :timeout, @default_timeout)
    max_frame_size = Keyword.get(opts, :max_frame_size)
    owner = Keyword.get(opts, :owner)
    lazy = Keyword.get(opts, :lazy, false)
    connect_caller = Keyword.get(opts, :connect_caller)

    with :ok <- validate_target_opt(target),
         :ok <- validate_module_opt(:transport, transport),
         :ok <- validate_module_opt(:codec, codec),
         :ok <- validate_max_frame_size_opt(max_frame_size),
         :ok <- validate_optional_pid_opt(:owner, owner),
         :ok <- validate_boolean_opt(:lazy, lazy),
         :ok <- validate_optional_pid_opt(:connect_caller, connect_caller),
         {:ok, valid_timeout} <- Usbmux.validate_timeout(timeout) do
      {:ok,
       %{
         target: target,
         endpoint: endpoint,
         transport: transport,
         codec: codec,
         pair_record: pair_record,
         timeout: valid_timeout,
         max_frame_size: max_frame_size,
         owner: owner,
         lazy: lazy,
         connect_caller: connect_caller
       }}
    end
  end

  defp validate_target_opt(nil), do: {:error, Error.new(:invalid_option, {:device, nil})}
  defp validate_target_opt(_target), do: :ok

  defp validate_module_opt(_key, mod) when is_atom(mod) and not is_nil(mod), do: :ok
  defp validate_module_opt(key, mod), do: {:error, Error.new(:invalid_option, {key, mod})}

  defp validate_max_frame_size_opt(nil), do: :ok

  defp validate_max_frame_size_opt(size)
       when is_integer(size) and size >= 0 and size <= @max_u32,
       do: :ok

  defp validate_max_frame_size_opt(size),
    do: {:error, Error.new(:invalid_option, {:max_frame_size, size})}

  defp validate_optional_pid_opt(_key, nil), do: :ok
  defp validate_optional_pid_opt(_key, pid) when is_pid(pid), do: :ok
  defp validate_optional_pid_opt(key, val), do: {:error, Error.new(:invalid_option, {key, val})}

  defp validate_boolean_opt(_key, val) when is_boolean(val), do: :ok
  defp validate_boolean_opt(key, val), do: {:error, Error.new(:invalid_option, {key, val})}

  defp start_and_attach_conn(cfg, sock, deadline) do
    conn_opts =
      [transport: cfg.transport, codec: cfg.codec]
      |> maybe_put_opt(:max_frame_size, cfg.max_frame_size)

    case LockdownConn.start_link(conn_opts) do
      {:ok, conn_pid} ->
        attach_started_conn(cfg, sock, conn_pid, deadline)

      {:error, %Error{} = err} ->
        :ok = cfg.transport.close(sock)
        {:error, err}

      {:error, reason} ->
        :ok = cfg.transport.close(sock)
        {:error, normalize_error(reason)}
    end
  end

  defp attach_started_conn(cfg, sock, conn_pid, deadline) do
    with :ok <- transfer_socket_to_conn(cfg.transport, sock, conn_pid),
         :ok <-
           safe_call(fn ->
             LockdownConn.attach(conn_pid, sock, Usbmux.remaining_timeout(deadline))
           end) do
      {:ok, conn_pid}
    else
      {:error, err} ->
        :ok = cfg.transport.close(sock)
        stop_conn(conn_pid)
        {:error, err}
    end
  end

  defp transfer_socket_to_conn(transport, sock, conn_pid) do
    case transport.controlling_process(sock, conn_pid) do
      :ok -> :ok
      {:error, reason} -> {:error, normalize_error(reason)}
    end
  end

  defp stop_conn(conn_pid) do
    LockdownConn.stop(conn_pid, @stop_conn_timeout)
  catch
    :exit, _ -> :ok
  end

  defp demonitor_ref(ref) when is_reference(ref) do
    Process.demonitor(ref, [:flush])
    :ok
  end

  defp demonitor_ref(_), do: :ok

  defp resolve_pair_record(ctx, opts, deadline, fetch_if_missing?) do
    case Keyword.fetch(opts, :pair_record) do
      {:ok, pr} when pr != nil ->
        {:ok, pr}

      _ ->
        cond do
          ctx.pair_record != nil ->
            {:ok, ctx.pair_record}

          fetch_if_missing? ->
            endpoint = Keyword.get(opts, :endpoint, ctx.endpoint)

            Usbmux.read_pair_record(
              ctx.device.udid,
              endpoint: endpoint,
              transport: ctx.transport,
              timeout: Usbmux.remaining_timeout(deadline)
            )

          true ->
            {:error, Error.new(:invalid_option, {:pair_record, nil})}
        end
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

  defp put_pair_record(server, pair_record) do
    GenServer.call(server, {:put_pair_record, pair_record}, @stop_conn_timeout)
  catch
    :exit, _ -> :ok
  end

  defp extract_timeout(opts) do
    if Keyword.keyword?(opts) do
      Usbmux.validate_timeout(Keyword.get(opts, :timeout, @default_timeout))
    else
      {:error, Error.new(:invalid_option, opts)}
    end
  end

  defp maybe_put_opt(opts, _key, nil), do: opts
  defp maybe_put_opt(opts, key, val), do: Keyword.put(opts, key, val)

  defp safe_call(fun) do
    fun.()
  catch
    :exit, {:timeout, _} -> {:error, Error.new(:timeout)}
    :exit, {:noproc, _} -> {:error, Error.new(:closed)}
    :exit, {:normal, _} -> {:error, Error.new(:closed)}
    :exit, {:shutdown, _} -> {:error, Error.new(:closed)}
    :exit, {{:shutdown, _}, _} -> {:error, Error.new(:closed)}
    :exit, {{:nodedown, _}, _} -> {:error, Error.new(:closed)}
  end

  defp normalize_error(:closed), do: Error.new(:closed)
  defp normalize_error(:timeout), do: Error.new(:timeout)
  defp normalize_error(%Error{} = err), do: err
  defp normalize_error(reason), do: Error.new(:transport_error, reason)
end
