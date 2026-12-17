defmodule Cordial.Lockdown do
  @moduledoc """
  Stateful `lockdownd` client wrapping `Cordial.Server.LockdownConn`.

  Manages connecting to `lockdownd` (port `62078`) over `usbmuxd`, request
  serialization, `StartSession`, mid-stream TLS upgrade, `StartService`,
  pairing (`Pair`, `ValidatePair`, `Unpair`), and `StopSession`.

  Each connection is a single `Cordial.Server.LockdownConn` process, which
  also carries the connection's device, endpoint, transport, and cached pair
  record as opaque metadata. The pid returned by `open/2` and `start_link/1`
  is that process.

  Prefer `open/2` for dynamic connections — it starts an unlinked `:temporary`
  connection under `Cordial.WorkerSupervisor` (or a custom `supervisor:`). Use
  `start_link/1` when placing a `Cordial.Lockdown` connection directly inside
  your own supervision tree.
  """

  alias Cordial.{Channel, Deadline, Device, Error, Usbmux, Worker}
  alias Cordial.Codec.Length, as: LengthCodec
  alias Cordial.Server.LockdownConn
  alias Cordial.Transport.{PairRecord, Socket}

  @lockdown_port 62_078
  @default_timeout 5_000
  @stop_conn_timeout 1_000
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
          conn: GenServer.server(),
          device: Device.t(),
          endpoint: Cordial.Transport.endpoint(),
          transport: module(),
          pair_record: map() | PairRecord.t() | nil
        }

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

  The `usbmuxd` connection is made in the calling process; the socket is
  then handed to a `Cordial.Server.LockdownConn` whose startup performs no
  I/O, so slow or stalled endpoints never block unrelated `open/2` calls under
  the same supervisor. If the caller exits mid-connect, its socket closes with
  it.

  ## Options

    * `:endpoint` — `usbmuxd` endpoint (default `{:local, "/var/run/usbmuxd"}`).
    * `:pair_record` — optional pair record map or `%Cordial.Transport.PairRecord{}`.
    * `:supervisor` — `DynamicSupervisor` name or pid (default `Cordial.WorkerSupervisor`).
    * `:timeout` — connect/setup timeout in milliseconds or `:infinity` (default `5_000`).
    * `:name` — optional `GenServer` registration name.
    * `:max_frame_size` — optional maximum `lockdownd` frame size in bytes.
    * `:transport` — optional `Cordial.Transport` module (default `Cordial.Transport.Socket`).
      `:timeout` cannot interrupt a custom transport's `connect/1`, which must
      bound itself.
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
    {supervisor, opts} = Keyword.pop(opts, :supervisor, Cordial.WorkerSupervisor)

    connect(Keyword.put(opts, :device, target), fn conn_opts ->
      spec = %{
        id: LockdownConn,
        start: {LockdownConn, :start_link, [conn_opts]},
        restart: :temporary
      }

      Worker.start_child(supervisor, spec)
    end)
  end

  @doc """
  Starts a linked connection (a `Cordial.Server.LockdownConn` process)
  suitable for placement directly under a caller's supervision tree.

  Connects synchronously in the calling process before starting the
  connection, so connection failures are reported directly as
  `{:error, %Cordial.Error{}}`. Prefer `open/2` for dynamic
  connections under a shared `DynamicSupervisor`.

  Requires `:device` (a `%Cordial.Device{}` or UDID string; `:udid` is also
  accepted as an alias). Supports the same options as `open/2` (except
  `:supervisor`).
  """
  @spec start_link(keyword()) :: GenServer.on_start()
  def start_link(opts) when is_list(opts) do
    connect(opts, &LockdownConn.start_link/1)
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
         deadline = Deadline.new(timeout),
         {:ok, ctx} <- context(server, Deadline.remaining(deadline)) do
      Worker.call(fn -> LockdownConn.query_type(ctx.conn, Deadline.remaining(deadline)) end)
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
         deadline = Deadline.new(timeout),
         {:ok, ctx} <- context(server, Deadline.remaining(deadline)) do
      value_opts = [
        domain: Keyword.get(opts, :domain),
        key: Keyword.get(opts, :key)
      ]

      Worker.call(fn ->
        LockdownConn.get_value(ctx.conn, value_opts, Deadline.remaining(deadline))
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
         deadline = Deadline.new(timeout),
         {:ok, ctx} <- context(server, Deadline.remaining(deadline)),
         {:ok, pair_record} <- resolve_pair_record(ctx, opts, deadline, true),
         {:ok, host_id, system_buid} <- extract_session_ids(pair_record, opts),
         :ok <-
           Worker.call(fn ->
             LockdownConn.start_session(
               ctx.conn,
               host_id,
               system_buid,
               pair_record,
               Deadline.remaining(deadline)
             )
           end) do
      put_pair_record(ctx, pair_record)
      :ok
    end
  end

  @doc """
  Sends a `StopSession` request for the active session.
  """
  @spec stop_session(GenServer.server(), keyword()) :: :ok | {:error, Error.t()}
  def stop_session(server, opts \\ []) when is_list(opts) do
    with {:ok, timeout} <- extract_timeout(opts),
         deadline = Deadline.new(timeout),
         {:ok, ctx} <- context(server, Deadline.remaining(deadline)) do
      Worker.call(fn -> LockdownConn.stop_session(ctx.conn, Deadline.remaining(deadline)) end)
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
         deadline = Deadline.new(timeout),
         {:ok, ctx} <- context(server, Deadline.remaining(deadline)) do
      Worker.call(fn ->
        LockdownConn.start_service(ctx.conn, service_name, Deadline.remaining(deadline))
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
         deadline = Deadline.new(timeout),
         {:ok, ctx} <- context(server, Deadline.remaining(deadline)),
         {:ok, pair_record} <- resolve_pair_record(ctx, opts, deadline, false),
         {:ok, wire_pair_record} <- sanitize_wire_pair_record(pair_record) do
      Worker.call(fn ->
        LockdownConn.pair(ctx.conn, wire_pair_record, Deadline.remaining(deadline))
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
         deadline = Deadline.new(timeout),
         {:ok, ctx} <- context(server, Deadline.remaining(deadline)),
         {:ok, pair_record} <- resolve_pair_record(ctx, opts, deadline, true),
         {:ok, wire_pair_record} <- sanitize_wire_pair_record(pair_record) do
      Worker.call(fn ->
        LockdownConn.validate_pair(
          ctx.conn,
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
  def unpair(server, opts \\ []) when is_list(opts) do
    with {:ok, timeout} <- extract_timeout(opts),
         deadline = Deadline.new(timeout),
         {:ok, ctx} <- context(server, Deadline.remaining(deadline)),
         {:ok, pair_record} <- resolve_pair_record(ctx, opts, deadline, true),
         {:ok, wire_pair_record} <- sanitize_wire_pair_record(pair_record) do
      Worker.call(fn ->
        LockdownConn.unpair(ctx.conn, wire_pair_record, Deadline.remaining(deadline))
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
         deadline = Deadline.new(timeout),
         {:ok, ctx} <- context(server, Deadline.remaining(deadline)) do
      Worker.call(fn -> LockdownConn.phase(ctx.conn, Deadline.remaining(deadline)) end)
    end
  end

  @doc """
  Stops the `Cordial.Lockdown` connection and closes its underlying socket.
  Idempotent if the process has already stopped.
  """
  @spec stop(GenServer.server(), keyword() | timeout()) :: :ok
  def stop(server, opts_or_timeout \\ @default_timeout) do
    timeout = resolve_stop_timeout(opts_or_timeout)
    Worker.stop(server, fn -> GenServer.stop(server, :normal, timeout) end)
  end

  defp resolve_stop_timeout(opts) when is_list(opts) do
    case extract_timeout(opts) do
      {:ok, t} -> t
      {:error, _} -> @default_timeout
    end
  end

  defp resolve_stop_timeout(t) when t == :infinity or (is_integer(t) and t >= 0), do: t
  defp resolve_stop_timeout(_other), do: @default_timeout

  @doc false
  @spec context(GenServer.server(), timeout()) :: {:ok, context()} | {:error, Error.t()}
  def context(server, timeout \\ @default_timeout) do
    with {:ok, meta} <- Worker.call(fn -> LockdownConn.meta(server, timeout) end) do
      {:ok, Map.put(meta, :conn, server)}
    end
  end

  # ---------------------------------------------------------------------------
  # Setup & helpers
  # ---------------------------------------------------------------------------

  # Connects to `lockdownd` in the calling process, starts a `LockdownConn`
  # with `start_conn` (which performs no I/O), and hands the socket over.
  defp connect(opts, start_conn) do
    with {:ok, cfg} <- parse_init_opts(opts),
         deadline = Deadline.new(cfg.timeout),
         {:ok, sock, device} <- open_lockdown_socket(cfg, deadline) do
      meta = %{
        device: device,
        endpoint: cfg.endpoint,
        transport: cfg.transport,
        pair_record: cfg.pair_record
      }

      conn_opts =
        [transport: cfg.transport, codec: cfg.codec, meta: meta, opener: self()]
        |> maybe_put_opt(:max_frame_size, cfg.max_frame_size)
        |> maybe_put_opt(:name, Keyword.get(opts, :name))

      case start_conn.(conn_opts) do
        {:ok, conn} ->
          attach(conn, cfg, sock, deadline)

        {:error, _} = err ->
          :ok = cfg.transport.close(sock)
          err
      end
    end
  end

  defp attach(conn, cfg, sock, deadline) do
    with :ok <- controlling_process(cfg.transport, sock, conn),
         :ok <-
           Worker.call(fn -> LockdownConn.attach(conn, sock, Deadline.remaining(deadline)) end) do
      if cfg.owner, do: watch_owner(cfg.owner, conn)
      {:ok, conn}
    else
      {:error, err} ->
        :ok = cfg.transport.close(sock)
        discard_conn(conn)
        {:error, err}
    end
  end

  # Unlinks first so a connection started by start_link/1 cannot take the
  # caller down with it.
  defp discard_conn(conn) do
    Process.unlink(conn)
    stop_or_kill(conn)
  end

  defp stop_or_kill(conn) do
    stop(conn, @stop_conn_timeout)
  catch
    :exit, _ -> Worker.kill(conn)
  end

  # Stops `conn` once `owner` exits (`Cordial.with_session/3` passes itself).
  defp watch_owner(owner, conn) do
    spawn(fn ->
      owner_ref = Process.monitor(owner)
      conn_ref = Process.monitor(conn)

      receive do
        {:DOWN, ^owner_ref, :process, _, _} -> stop_or_kill(conn)
        {:DOWN, ^conn_ref, :process, _, _} -> :ok
      end
    end)

    :ok
  end

  defp open_lockdown_socket(cfg, deadline) do
    with {:ok, %Device{} = device} <-
           Usbmux.resolve_device(
             cfg.target,
             endpoint: cfg.endpoint,
             transport: cfg.transport,
             timeout: Deadline.remaining(deadline)
           ),
         {:ok, %Channel{socket: sock}} <-
           Usbmux.connect(
             device,
             @lockdown_port,
             endpoint: cfg.endpoint,
             transport: cfg.transport,
             timeout: Deadline.remaining(deadline)
           ) do
      {:ok, sock, device}
    end
  end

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

    with :ok <- validate_target_opt(target),
         :ok <- validate_module_opt(:transport, transport),
         :ok <- validate_module_opt(:codec, codec),
         :ok <- validate_max_frame_size_opt(max_frame_size),
         :ok <- validate_optional_pid_opt(:owner, owner),
         {:ok, valid_timeout} <- Deadline.validate_timeout(timeout) do
      {:ok,
       %{
         target: target,
         endpoint: endpoint,
         transport: transport,
         codec: codec,
         pair_record: pair_record,
         timeout: valid_timeout,
         max_frame_size: max_frame_size,
         owner: owner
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

  # A transfer to a process that has already exited fails with `:badarg`.
  defp controlling_process(transport, sock, pid) do
    case transport.controlling_process(sock, pid) do
      :ok ->
        :ok

      {:error, reason} ->
        {:error, if(Process.alive?(pid), do: Error.from_reason(reason), else: Error.new(:closed))}
    end
  end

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
              timeout: Deadline.remaining(deadline)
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

  defp put_pair_record(ctx, pair_record) do
    meta = ctx |> Map.delete(:conn) |> Map.put(:pair_record, pair_record)
    LockdownConn.put_meta(ctx.conn, meta, @stop_conn_timeout)
  catch
    :exit, _ -> :ok
  end

  defp extract_timeout(opts), do: Deadline.fetch_timeout(opts, @default_timeout)

  defp maybe_put_opt(opts, _key, nil), do: opts
  defp maybe_put_opt(opts, key, val), do: Keyword.put(opts, key, val)
end
