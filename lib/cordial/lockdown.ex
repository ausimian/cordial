defmodule Cordial.Lockdown do
  @moduledoc """
  Stateful `lockdownd` client wrapping `Cordial.Server.LockdownConn`.

  Manages connecting to `lockdownd` (port `62078`) over `usbmuxd`, request
  serialization, `StartSession`, mid-stream TLS upgrade, `StartService`,
  pairing (`Pair`, `ValidatePair`, `Unpair`), and `StopSession`.

  Each connection is a single `Cordial.Server.LockdownConn` process, which
  also carries the connection's device, endpoint, transport, and cached pair
  record as opaque metadata. The pid returned by `open/2` and `start_link/1`
  is that process. Use sessions only on the node that opened them. Each
  operation resolves a registered name once and rejects remote PIDs.
  Serialising a session or transferring it to another VM is unsupported.

  Prefer `open/2` for dynamic connections — it starts an unlinked `:temporary`
  connection under `Cordial.WorkerSupervisor` (or a custom `supervisor:`). Use
  `start_link/1` when placing a `Cordial.Lockdown` connection directly inside
  your own supervision tree.
  """

  alias Cordial.{Channel, Deadline, Device, Error, Options, Usbmux, Worker}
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
          conn: pid(),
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

  Discovered devices supply their own endpoint and transport. Conflicting
  overrides raise `ArgumentError` before connecting.

  ## Options

    * `:endpoint` — `usbmuxd` endpoint (default `{:local, "/var/run/usbmuxd"}`).
    * `:pair_record` — optional pair record map or `%Cordial.Transport.PairRecord{}`.
    * `:supervisor` — local `DynamicSupervisor` name or PID (default `Cordial.WorkerSupervisor`).
    * `:timeout` — connect/setup timeout in milliseconds or `:infinity` (default `5_000`).
    * `:name` — optional `GenServer` registration name.
    * `:max_frame_size` — optional maximum `lockdownd` frame size in bytes.
    * `:transport` — optional `Cordial.Transport` module (default `Cordial.Transport.Socket`).
    * `:codec` — optional `Cordial.Codec` module (default `Cordial.Codec.Length`).
  """
  @spec open(Device.t() | String.t(), keyword()) :: {:ok, pid()} | {:error, Error.t()}
  def open(target, opts \\ [])

  def open(target, opts) when is_list(opts) do
    {supervisor, opts} =
      opts |> Options.keyword!() |> Keyword.pop(:supervisor, Cordial.WorkerSupervisor)

    Options.server!(supervisor, :supervisor)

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

  # ---------------------------------------------------------------------------
  # Protocol Client API
  # ---------------------------------------------------------------------------

  @doc """
  Sends a `QueryType` request to `lockdownd`.
  """
  @spec query_type(GenServer.server(), keyword()) :: {:ok, String.t()} | {:error, Error.t()}
  def query_type(server, opts \\ []) when is_list(opts) do
    deadline = Deadline.new(fetch_timeout!(opts))

    with {:ok, ctx} <- context(server, Deadline.remaining(deadline)) do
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
    deadline = Deadline.new(fetch_timeout!(opts))

    with {:ok, ctx} <- context(server, Deadline.remaining(deadline)) do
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
  UDID. A missing or unusable UDID returns an `:invalid_udid` error before
  any pair record request.

  ## Options

    * `:pair_record` — explicit pair record map or `%Cordial.Transport.PairRecord{}`.
    * `:host_id` — optional `HostID` override.
    * `:system_buid` — optional `SystemBUID` override.
    * `:endpoint` — must match the connection if supplied.
    * `:timeout` — timeout in milliseconds or `:infinity` (default `5_000`).
  """
  @spec start_session(GenServer.server(), keyword()) :: :ok | {:error, Error.t()}
  def start_session(server, opts \\ []) when is_list(opts) do
    deadline = Deadline.new(fetch_timeout!(opts))

    with {:ok, ctx} <- context(server, Deadline.remaining(deadline)),
         :ok <- Usbmux.validate_route!(ctx, opts),
         {:ok, pair_record} <- resolve_pair_record(ctx, opts, deadline),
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
    deadline = Deadline.new(fetch_timeout!(opts))

    with {:ok, ctx} <- context(server, Deadline.remaining(deadline)) do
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
  def pair(server, opts \\ []) when is_list(opts) do
    deadline = Deadline.new(fetch_timeout!(opts))

    with {:ok, ctx} <- context(server, Deadline.remaining(deadline)),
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
    deadline = Deadline.new(fetch_timeout!(opts))

    with {:ok, ctx} <- context(server, Deadline.remaining(deadline)),
         {:ok, pair_record} <- resolve_pair_record(ctx, opts, deadline),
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
    deadline = Deadline.new(fetch_timeout!(opts))

    with {:ok, ctx} <- context(server, Deadline.remaining(deadline)),
         {:ok, pair_record} <- resolve_pair_record(ctx, opts, deadline),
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
    with {:ok, pid} <- Worker.local_pid(server),
         {:ok, meta} <- Worker.call(fn -> LockdownConn.meta(pid, timeout) end) do
      {:ok, Map.put(meta, :conn, pid)}
    end
  end

  # ---------------------------------------------------------------------------
  # Setup & helpers
  # ---------------------------------------------------------------------------

  # Connects to `lockdownd` in the calling process, starts a `LockdownConn`
  # with `start_conn` (which performs no I/O), and hands the socket over.
  defp connect(opts, start_conn) do
    opts = Options.keyword!(opts)
    target = Keyword.get(opts, :device) || Keyword.get(opts, :udid)

    cfg = parse_init_opts!(target, Usbmux.bind_route!(target, opts))
    deadline = Deadline.new(cfg.timeout)

    with {:ok, sock, device} <- open_lockdown_socket(cfg, deadline) do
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

      with {:ok, conn} <- start_conn_or_close(start_conn, conn_opts, cfg.transport, sock) do
        attach(conn, cfg, sock, deadline)
      end
    end
  end

  # Closes `sock` if starting the connection fails or raises (for example,
  # from a `{:via, ...}` supervisor lookup), so the socket never outlives
  # the failed open.
  defp start_conn_or_close(start_conn, conn_opts, transport, sock) do
    case start_conn.(conn_opts) do
      {:ok, conn} ->
        {:ok, conn}

      {:error, _} = err ->
        :ok = transport.close(sock)
        err
    end
  catch
    kind, reason ->
      :ok = transport.close(sock)
      :erlang.raise(kind, reason, __STACKTRACE__)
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

  defp parse_init_opts!(target, opts) do
    transport = Keyword.get(opts, :transport, Socket)
    codec = Keyword.get(opts, :codec, LengthCodec)
    max_frame_size = Keyword.get(opts, :max_frame_size)
    owner = Keyword.get(opts, :owner)

    if target == nil, do: Options.invalid!(:device, nil)
    module!(:transport, transport)
    module!(:codec, codec)
    max_frame_size!(max_frame_size)
    unless owner == nil or is_pid(owner), do: Options.invalid!(:owner, owner)
    Options.name!(Keyword.get(opts, :name), :name)

    %{
      target: target,
      endpoint: Keyword.get(opts, :endpoint, Socket.default_endpoint()),
      transport: transport,
      codec: codec,
      pair_record: Keyword.get(opts, :pair_record),
      timeout: fetch_timeout!(opts),
      max_frame_size: max_frame_size,
      owner: owner
    }
  end

  defp module!(_key, mod) when is_atom(mod) and mod != nil, do: :ok
  defp module!(key, mod), do: Options.invalid!(key, mod)

  defp max_frame_size!(nil), do: :ok
  defp max_frame_size!(size) when is_integer(size) and size >= 0 and size <= @max_u32, do: :ok
  defp max_frame_size!(size), do: Options.invalid!(:max_frame_size, size)

  # A transfer to a process that has already exited fails with `:badarg`.
  defp controlling_process(transport, sock, pid) do
    case transport.controlling_process(sock, pid) do
      :ok ->
        :ok

      {:error, reason} ->
        {:error, if(Process.alive?(pid), do: Error.from_reason(reason), else: Error.new(:closed))}
    end
  end

  @doc false
  def resolve_pair_record(ctx, opts, deadline), do: resolve_pair_record(ctx, opts, deadline, true)

  defp resolve_pair_record(ctx, opts, deadline, fetch_if_missing?) do
    explicit = Keyword.get(opts, :pair_record)

    cond do
      explicit != nil -> {:ok, explicit}
      ctx.pair_record != nil -> {:ok, ctx.pair_record}
      fetch_if_missing? -> fetch_pair_record(ctx, deadline)
      true -> {:error, Error.new(:invalid_option, {:pair_record, nil})}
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

  defp put_pair_record(ctx, pair_record) do
    meta = ctx |> Map.delete(:conn) |> Map.put(:pair_record, pair_record)
    LockdownConn.put_meta(ctx.conn, meta, @stop_conn_timeout)
  catch
    :exit, _ -> :ok
  end

  defp fetch_timeout!(opts), do: Options.fetch_timeout!(opts, @default_timeout)

  defp maybe_put_opt(opts, _key, nil), do: opts
  defp maybe_put_opt(opts, key, val), do: Keyword.put(opts, key, val)
end
