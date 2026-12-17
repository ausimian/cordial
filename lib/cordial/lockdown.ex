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
          conn: pid(),
          device: Device.t(),
          endpoint: Cordial.Transport.endpoint(),
          transport: module(),
          pair_record: map() | PairRecord.t() | nil
        }

  @type t :: %__MODULE__{
          conn: pid() | nil,
          device: Device.t() | nil,
          endpoint: Cordial.Transport.endpoint() | nil,
          transport: module() | nil,
          pair_record: map() | PairRecord.t() | nil,
          owner_mon: reference() | nil,
          opener_mon: reference() | nil
        }

  defstruct [:conn, :device, :endpoint, :transport, :pair_record, :owner_mon, :opener_mon]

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
  then handed to a worker whose startup performs no I/O, so slow or stalled
  endpoints never block unrelated `open/2` calls under the same supervisor.
  If the caller exits mid-connect, its socket closes with it.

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
    {supervisor, child_opts} = Keyword.pop(opts, :supervisor, Cordial.WorkerSupervisor)
    child_opts = Keyword.put(child_opts, :device, target)

    with {:ok, cfg} <- parse_init_opts(child_opts),
         deadline = Deadline.new(cfg.timeout),
         {:ok, sock, device} <- open_lockdown_socket(cfg, deadline) do
      child_opts = [{:handoff, {device, self()}} | child_opts]
      hand_off(supervisor, child_opts, cfg.transport, sock, deadline)
    end
  end

  # Starts the worker (no I/O), transfers `sock` to it, and asks it to attach.
  defp hand_off(supervisor, child_opts, transport, sock, deadline) do
    case start_worker(supervisor, child_opts) do
      {:ok, pid} ->
        case attach_worker(pid, transport, sock, deadline) do
          :ok ->
            {:ok, pid}

          {:error, err} ->
            :ok = transport.close(sock)
            discard_worker(pid, err)
            {:error, err}
        end

      {:error, err} ->
        :ok = transport.close(sock)
        {:error, err}
    end
  end

  defp attach_worker(pid, transport, sock, deadline) do
    with :ok <- controlling_process(transport, sock, pid) do
      Worker.call(fn ->
        GenServer.call(pid, {:attach, sock, deadline}, Deadline.remaining(deadline))
      end)
    end
  end

  defp discard_worker(pid, %Error{reason: :timeout}), do: Worker.kill(pid)
  defp discard_worker(pid, _err), do: stop(pid, @stop_conn_timeout)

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
      # Only a direct start_link/1 connects (bounded by :timeout) during init.
      init_timeout = if Keyword.has_key?(opts, :handoff), do: nil, else: cfg.timeout

      start_opts =
        []
        |> maybe_put_opt(:name, Keyword.get(opts, :name))
        |> maybe_put_opt(:timeout, init_timeout)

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
    Worker.call(fn -> GenServer.call(server, :context, timeout) end)
  end

  # ---------------------------------------------------------------------------
  # GenServer callbacks
  # ---------------------------------------------------------------------------

  @impl GenServer
  def init(opts) when is_list(opts) do
    Process.flag(:trap_exit, true)

    with {:ok, cfg} <- parse_init_opts(opts),
         {:ok, conn} <- start_conn(cfg) do
      state = %__MODULE__{
        conn: conn,
        endpoint: cfg.endpoint,
        transport: cfg.transport,
        pair_record: cfg.pair_record,
        owner_mon: if(is_pid(cfg.owner), do: Process.monitor(cfg.owner))
      }

      case Keyword.get(opts, :handoff) do
        {device, opener} ->
          {:ok, %{state | device: device, opener_mon: Process.monitor(opener)}}

        nil ->
          connect_init(state, cfg)
      end
    end
  end

  def init(invalid) do
    {:error, Error.new(:invalid_option, invalid)}
  end

  defp connect_init(state, cfg) do
    deadline = Deadline.new(cfg.timeout)

    with {:ok, sock, device} <- open_lockdown_socket(cfg, deadline),
         :ok <- attach_conn(state, sock, deadline) do
      {:ok, %{state | device: device}}
    else
      {:error, err} ->
        stop_conn(state.conn)
        {:error, err}
    end
  end

  @impl GenServer
  def handle_call({:attach, sock, deadline}, _from, %__MODULE__{opener_mon: ref} = state)
      when is_reference(ref) do
    state = %{state | opener_mon: nil}

    # `false` if the opener already exited: nobody is left to own the result.
    if Process.demonitor(ref, [:flush, :info]) do
      case attach_conn(state, sock, deadline) do
        :ok -> {:reply, :ok, state}
        {:error, _} = err -> {:stop, :normal, err, state}
      end
    else
      :ok = state.transport.close(sock)
      {:stop, :normal, state}
    end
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
  def handle_info({:EXIT, conn_pid, reason}, %__MODULE__{conn: conn_pid} = state) do
    {:stop, reason, %{state | conn: nil}}
  end

  def handle_info({:DOWN, ref, :process, _pid, _reason}, %__MODULE__{} = state)
      when ref == state.owner_mon or ref == state.opener_mon do
    {:stop, :normal, state}
  end

  def handle_info(_msg, state) do
    {:noreply, state}
  end

  @impl GenServer
  def terminate(_reason, %__MODULE__{conn: conn_pid}) do
    if is_pid(conn_pid), do: stop_conn(conn_pid)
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

    Worker.start_child(supervisor, spec)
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

  defp start_conn(cfg) do
    conn_opts =
      maybe_put_opt(
        [transport: cfg.transport, codec: cfg.codec],
        :max_frame_size,
        cfg.max_frame_size
      )

    case LockdownConn.start_link(conn_opts) do
      {:ok, conn_pid} -> {:ok, conn_pid}
      {:error, reason} -> {:error, Error.from_reason(reason)}
    end
  end

  # Transfers `sock` (owned by the calling process) to the connection and
  # arms it, closing `sock` on failure.
  defp attach_conn(%__MODULE__{conn: conn, transport: transport}, sock, deadline) do
    with :ok <- controlling_process(transport, sock, conn),
         :ok <-
           Worker.call(fn -> LockdownConn.attach(conn, sock, Deadline.remaining(deadline)) end) do
      :ok
    else
      {:error, _} = err ->
        :ok = transport.close(sock)
        err
    end
  end

  # A transfer to a process that has already exited fails with `:badarg`.
  defp controlling_process(transport, sock, pid) do
    case transport.controlling_process(sock, pid) do
      :ok ->
        :ok

      {:error, reason} ->
        {:error, if(Process.alive?(pid), do: Error.from_reason(reason), else: Error.new(:closed))}
    end
  end

  defp stop_conn(conn_pid) do
    LockdownConn.stop(conn_pid, @stop_conn_timeout)
  catch
    :exit, _ -> :ok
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

  defp put_pair_record(server, pair_record) do
    GenServer.call(server, {:put_pair_record, pair_record}, @stop_conn_timeout)
  catch
    :exit, _ -> :ok
  end

  defp extract_timeout(opts), do: Deadline.fetch_timeout(opts, @default_timeout)

  defp maybe_put_opt(opts, _key, nil), do: opts
  defp maybe_put_opt(opts, key, val), do: Keyword.put(opts, key, val)
end
