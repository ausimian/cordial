defmodule Cordial.Lockdown do
  @moduledoc """
  Client for `lockdownd` (port `62078`), reached through `usbmuxd`.

  `connect/2` returns a `Cordial.Lockdown.Conn`, an unauthenticated
  connection for inspection and pairing. `start_session/2` authenticates it,
  upgrading to TLS when the device asks for it, and returns a
  `Cordial.Session`. Both are values that wrap a passive socket owned by the
  calling process. No process runs behind them.

      {:ok, conn} = Cordial.Lockdown.connect(udid)
      {:ok, session} = Cordial.Lockdown.start_session(conn)
      {:ok, %{port: port}} = Cordial.Lockdown.start_service(session, "com.apple.afc")
      :ok = Cordial.Lockdown.stop_session(session)

  Use `with_connection/3` for scoped inspection or pairing and
  `Cordial.with_session/3` for scoped authenticated work.

  ## Requests

  Each request is synchronous: it writes one frame and reads one reply
  within its `:timeout`. Issue requests from one process at a time.
  `query_type/2`, `get_value/2`, `pair/2`, `validate_pair/2` and `unpair/2`
  accept either value. `start_service/3` and `stop_session/2` need a
  session and return a `:not_authenticated` error for a connection.

  A reply carrying a device error leaves the connection usable. A timeout
  once the request is being written, a transport failure or a malformed
  frame closes the socket, and later requests return a `:closed` error.
  A request whose timeout expires before anything is written returns a
  `:timeout` error and leaves the connection usable.

  ## Lifetime

  Once `start_session/2` succeeds, the connection belongs to the returned
  session. Stop using the `Conn`. `stop_session/2` sends `StopSession` and
  always closes the socket. `close/1` closes it without sending anything.
  To authenticate again, connect again.

  The socket closes when its owning process exits. Use
  `Cordial.Lockdown.Conn.controlling_process/2` or
  `Cordial.Session.controlling_process/2` to hand one over, for example to
  a process in your own supervision tree.
  """

  alias Cordial.{Channel, Deadline, Device, Error, Options, Session, Transport, Usbmux}
  alias Cordial.Lockdown.Conn
  alias Cordial.Machine.Lockdown, as: Machine
  alias Cordial.Transport.{PairRecord, Socket}
  alias Cordial.Wire.LengthFrame

  @lockdown_port 62_078
  @header_size 4
  @default_timeout 5_000
  @default_max_frame_size 16 * 1024 * 1024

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

  @typedoc "A connection in either phase."
  @type target :: Conn.t() | Session.t()

  # ---------------------------------------------------------------------------
  # Lifecycle API
  # ---------------------------------------------------------------------------

  @doc """
  Connects to `lockdownd` on `target` (a `%Cordial.Device{}` or UDID).

  Resolves a UDID through `usbmuxd`, opens the tunnel and returns once the
  connection is ready, all in the calling process. No pair record is read
  and no session starts.

  Discovered devices supply their own endpoint and transport. Conflicting
  overrides raise `ArgumentError` before connecting.

  ## Options

    * `:endpoint` — `usbmuxd` endpoint (default `{:local, "/var/run/usbmuxd"}`).
    * `:timeout` — setup timeout in milliseconds or `:infinity` (default `5_000`).
    * `:max_frame_size` — optional maximum `lockdownd` reply size in bytes
      (default 16 MiB).
    * `:transport` — optional `Cordial.Transport` module (default `Cordial.Transport.Socket`).
  """
  @spec connect(Device.t() | String.t(), keyword()) :: {:ok, Conn.t()} | {:error, Error.t()}
  def connect(target, opts \\ []) do
    opts = Options.validate!(opts, :connect)

    unless is_binary(target) or match?(%Device{id: id} when is_integer(id) and id >= 0, target),
      do: raise(ArgumentError, "invalid target")

    opts = target |> Usbmux.bind_route!(opts) |> Options.validate_endpoint!()
    endpoint = Keyword.get(opts, :endpoint, Socket.default_endpoint())
    transport = Keyword.get(opts, :transport, Socket)
    deadline = Deadline.new(Keyword.get(opts, :timeout, @default_timeout))
    route = [endpoint: endpoint, transport: transport]

    with :ok <- unexpired(deadline),
         {:ok, device} <- Usbmux.resolve_device(target, timed(route, deadline)),
         :ok <- unexpired(deadline),
         {:ok, %Channel{socket: socket}} <-
           Usbmux.connect(device, @lockdown_port, timed(route, deadline)) do
      link = %{
        transport: transport,
        socket: socket,
        device: routed(device, endpoint, transport),
        endpoint: endpoint,
        max_frame_size: Keyword.get(opts, :max_frame_size) || @default_max_frame_size
      }

      connected(link, deadline)
    end
  end

  # `device/1` hands this back to the caller, so a hand-built device takes
  # the route it was reached by. Without one, a later call would fall back
  # to the local daemon, where the same ID can be another phone.
  defp routed(%Device{origin: nil} = device, endpoint, transport) do
    %{device | origin: %{endpoint: endpoint, transport: transport}}
  end

  defp routed(device, _endpoint, _transport), do: device

  # No stage of setup starts once the budget is spent.
  defp unexpired(deadline) do
    if Deadline.remaining(deadline) == 0, do: {:error, Error.new(:timeout)}, else: :ok
  end

  # Setup that finishes after its deadline is a timeout, not a connection.
  defp connected(link, deadline) do
    if Deadline.remaining(deadline) == 0 do
      close_link(link, Deadline.remaining(deadline))
      {:error, Error.new(:timeout)}
    else
      {:ok, Conn.new(link)}
    end
  end

  @doc """
  Runs `fun.(conn)` on a fresh connection and closes it afterwards.

  Use this for device inspection or pairing before authentication. Setup
  accepts the options of `connect/2`, and the timeout applies to setup.

      Cordial.Lockdown.with_connection(device, &Cordial.Lockdown.query_type/1)

      Cordial.Lockdown.with_connection(udid, fn conn ->
        Cordial.Lockdown.pair(conn, pair_record: record)
      end)

  A setup error skips the callback. Otherwise the callback runs in the
  caller and its result, exception, throw or exit propagates unchanged after
  the socket is closed.

  Cleanup closes the connection this function opened. A session you start
  in the callback takes over the socket and is yours to end: call
  `stop_session/2` or `close/1` on it before returning. Use
  `Cordial.with_session/3` for managed authentication.
  """
  @spec with_connection(Device.t() | String.t(), (Conn.t() -> result)) ::
          result | {:error, Error.t()}
        when result: term()
  @spec with_connection(Device.t() | String.t(), keyword(), (Conn.t() -> result)) ::
          result | {:error, Error.t()}
        when result: term()
  def with_connection(target, opts \\ [], fun) when is_function(fun, 1) do
    with {:ok, conn} <- connect(target, opts) do
      try do
        fun.(conn)
      after
        close(conn)
      end
    end
  end

  @doc """
  Closes a connection or session without sending a Lockdown request.
  Repeated calls are safe.

  `timeout` is the budget in milliseconds for waiting for the peer. TLS
  shutdown waits for at most 50 ms (the default), even with `:infinity`.
  Use `0` to close without waiting.
  """
  @spec close(target(), timeout()) :: :ok
  def close(target, timeout \\ Transport.default_close_timeout()) do
    timeout = Options.timeout!(timeout)
    target |> resolve!() |> link_of() |> close_link(timeout)
  end

  # ---------------------------------------------------------------------------
  # Protocol Client API
  # ---------------------------------------------------------------------------

  @doc """
  Sends a `QueryType` request to `lockdownd`.
  """
  @spec query_type(target(), keyword()) :: {:ok, String.t()} | {:error, Error.t()}
  def query_type(target, opts \\ []) do
    deadline = Deadline.new(fetch_timeout!(opts))
    request(resolve!(target), :query_type, deadline)
  end

  @doc """
  Sends a `GetValue` request to `lockdownd`.

  ## Options

    * `:domain` — optional domain string (default `nil`).
    * `:key` — optional key string (default `nil`).
    * `:timeout` — request timeout in milliseconds or `:infinity` (default `5_000`).
  """
  @spec get_value(target(), keyword()) :: {:ok, term()} | {:error, Error.t()}
  def get_value(target, opts \\ []) do
    opts = Options.validate!(opts, :get_value)
    deadline = Deadline.new(Keyword.get(opts, :timeout, @default_timeout))
    request = {:get_value, Keyword.get(opts, :domain), Keyword.get(opts, :key)}
    request(resolve!(target), request, deadline)
  end

  @doc """
  Starts an authenticated `lockdownd` session on `conn`, performing a
  mid-stream TLS upgrade when `lockdownd` returns `EnableSessionSSL: true`.

  On success the connection belongs to the returned session. Stop using
  `conn`. If `lockdownd` rejects the request, `conn` stays usable, so you can
  pair and try again.

  If `:pair_record` is not given, the pair record is fetched from `usbmuxd`
  using the connected device's UDID. A missing or unusable UDID returns an
  `:invalid_udid` error before any pair record request.

  ## Options

    * `:pair_record` — explicit pair record map or `%Cordial.Transport.PairRecord{}`.
    * `:host_id` — optional `HostID` override.
    * `:system_buid` — optional `SystemBUID` override.
    * `:transport` — must match the connection if supplied.
    * `:endpoint` — must match the connection if supplied.
    * `:timeout` — timeout in milliseconds or `:infinity` (default `5_000`).
  """
  @spec start_session(Conn.t(), keyword()) :: {:ok, Session.t()} | {:error, Error.t()}
  def start_session(conn, opts \\ []) do
    opts = Options.validate!(opts, :start_session)
    deadline = Deadline.new(Keyword.get(opts, :timeout, @default_timeout))

    case resolve!(conn) do
      {:conn, link} ->
        Usbmux.validate_route!(link, opts)

        with {:ok, pair_record} <- session_pair_record(link, opts, deadline),
             {:ok, host_id, system_buid} <- extract_session_ids(pair_record, opts) do
          authenticate(link, {:start_session, host_id, system_buid, pair_record}, deadline)
        end

      {:session, _state} ->
        {:error, Error.new(:invalid_state, :session_active)}
    end
  end

  defp authenticate(link, {:start_session, _, _, pair_record} = request, deadline) do
    case exchange(link, Machine.new(), request, deadline) do
      {:ok, machine, link} -> {:ok, Session.new(link, machine, pair_record)}
      {{:error, _} = error, _machine, _link} -> error
    end
  end

  @doc """
  Sends a `StopSession` request and closes the socket.

  The socket is closed whatever the outcome, including when the device
  returns an error or the request times out. A `Cordial.Lockdown.Conn`
  returns a `:not_authenticated` error and stays open.
  """
  @spec stop_session(target(), keyword()) :: :ok | {:error, Error.t()}
  def stop_session(session, opts \\ []) do
    deadline = Deadline.new(fetch_timeout!(opts))

    case resolve!(session) do
      {:conn, _link} = conn ->
        request(conn, :stop_session, deadline)

      {:session, %{link: link}} = resolved ->
        try do
          request(resolved, :stop_session, deadline)
        after
          close_link(link, Deadline.remaining(deadline))
        end
    end
  end

  @doc """
  Requests `lockdownd` to start `service_name` on the device, returning
  `{:ok, %{port: port, ssl?: ssl?}}`. Requires a session.
  """
  @spec start_service(target(), String.t(), keyword()) ::
          {:ok, %{port: 1..65_535, ssl?: boolean()}} | {:error, Error.t()}
  def start_service(session, service_name, opts \\ [])

  def start_service(session, service_name, opts)
      when is_binary(service_name) and byte_size(service_name) > 0 do
    deadline = Deadline.new(fetch_timeout!(opts))
    request(resolve!(session), {:start_service, service_name}, deadline)
  end

  @doc """
  Sends a `Pair` request to `lockdownd`.

  Expects `:pair_record` (a plist-encodable map) in `opts`. A session that
  authenticated with a record map uses that one by default. A
  `Cordial.Transport.PairRecord` struct holds decoded keys and cannot be
  sent. Only public protocol fields
  are transmitted; private keys such as `HostPrivateKey` are always stripped
  before sending.
  """
  @spec pair(target(), keyword()) :: {:ok, map()} | {:error, Error.t()}
  def pair(target, opts \\ []), do: pair_request(target, opts, :pair, false)

  @doc """
  Sends a `ValidatePair` request to `lockdownd`.

  Uses `:pair_record` from `opts`, or the record a session authenticated
  with, or fetches the pair record from `usbmuxd` by UDID. Private keys such
  as `HostPrivateKey` are always stripped before sending.
  """
  @spec validate_pair(target(), keyword()) :: :ok | {:error, Error.t()}
  def validate_pair(target, opts \\ []), do: pair_request(target, opts, :validate_pair, true)

  @doc """
  Sends an `Unpair` request to `lockdownd`.

  Uses `:pair_record` from `opts`, or the record a session authenticated
  with, or fetches the pair record from `usbmuxd` by UDID. Private keys such
  as `HostPrivateKey` are always stripped before sending.
  """
  @spec unpair(target(), keyword()) :: :ok | {:error, Error.t()}
  def unpair(target, opts \\ []), do: pair_request(target, opts, :unpair, true)

  defp pair_request(target, opts, kind, fetch_if_missing?) do
    opts = Options.validate!(opts, :pair)
    deadline = Deadline.new(Keyword.get(opts, :timeout, @default_timeout))
    resolved = resolve!(target)

    with {:ok, wire_pair_record} <- wire_pair_record(resolved, opts, deadline, fetch_if_missing?) do
      request(resolved, {kind, wire_pair_record}, deadline)
    end
  end

  # ---------------------------------------------------------------------------
  # Synchronous driver for `Cordial.Machine.Lockdown`
  # ---------------------------------------------------------------------------

  defp resolve!(target) do
    case Conn.fetch(target) do
      {:ok, link} -> {:conn, link}
      :error -> resolve_session!(target)
    end
  end

  defp resolve_session!(target) do
    case Session.fetch(target) do
      {:ok, state} -> {:session, state}
      :error -> raise ArgumentError, "invalid target"
    end
  end

  defp request({:conn, link}, request, deadline) do
    link |> exchange(Machine.new(), request, deadline) |> elem(0)
  end

  defp request({:session, %{link: link, machine: machine}}, request, deadline) do
    link |> exchange(machine, request, deadline) |> elem(0)
  end

  # Runs one request to completion. The socket was untouched only if a
  # transport callback raised before the machine asked to close it.
  defp exchange(link, machine, request, deadline) do
    {machine, actions} = Machine.step(machine, {:request, request})
    run(actions, machine, link, deadline, nil)
  catch
    kind, reason ->
      close_link(link, Deadline.remaining(deadline))
      :erlang.raise(kind, reason, __STACKTRACE__)
  end

  defp run([], machine, link, _deadline, result), do: {result, machine, link}

  defp run([{:reply, result} | rest], machine, link, deadline, _result) do
    run(rest, machine, link, deadline, result)
  end

  defp run([:close | rest], machine, link, deadline, result) do
    close_link(link, Deadline.remaining(deadline))
    run(rest, machine, link, deadline, result)
  end

  defp run([{:send, message} | _rest], machine, link, deadline, _result) do
    case send_request(link, message, deadline) do
      {:unsent, err} -> {{:error, err}, machine, link}
      event -> advance(machine, event, link, deadline)
    end
  end

  defp run([{:upgrade_tls, pair_record} | _rest], machine, link, deadline, _result) do
    {event, link} = upgrade_tls(link, pair_record, deadline)
    advance(machine, event, link, deadline)
  end

  defp advance(machine, event, link, deadline) do
    {machine, actions} = Machine.step(machine, event)
    run(actions, machine, link, deadline, nil)
  end

  # Nothing has been written until `send/3` starts, so an encoding failure
  # or an expired budget leaves the stream intact. After that, even a
  # timeout can mean a partial write.
  defp send_request(link, message, deadline) do
    with {:ok, frame} <- LengthFrame.encode_plist(message),
         :ok <- probe(link),
         timeout when timeout != 0 <- Deadline.remaining(deadline) do
      case link.transport.send(link.socket, frame, timeout) do
        :ok -> recv_frame(link, deadline)
        {:error, reason} -> late(failure(reason), deadline)
      end
    else
      {:error, %Error{} = err} -> {:unsent, err}
      0 -> {:unsent, Error.new(:timeout)}
      {:out_of_step, event} -> event
    end
  end

  # Bytes waiting before a request were not asked for, and the exact-length
  # read would take them as this request's reply. The same read notices a
  # socket that closed while idle.
  defp probe(link) do
    case link.transport.recv(link.socket, 0, 0) do
      {:ok, _data} ->
        {:out_of_step, {:error, Error.new(:invalid_frame, :unexpected_unsolicited_data)}}

      {:error, reason} ->
        case failure(reason) do
          :timeout -> :ok
          event -> {:out_of_step, event}
        end
    end
  end

  # Exact-length reads never consume bytes past the reply, such as the
  # start of a TLS handshake.
  defp recv_frame(link, deadline) do
    with {:ok, <<size::unsigned-big-32>>} <- recv(link, @header_size, deadline),
         :ok <- check_frame_size(size, link.max_frame_size),
         {:ok, payload} <- recv_payload(link, size, deadline),
         {:ok, message} <- LengthFrame.decode_raw_plist(payload) do
      late({:frame, message}, deadline)
    else
      {:ok, _short} -> late({:error, Error.new(:invalid_frame, :incomplete_frame)}, deadline)
      {:error, reason} -> late(failure(reason), deadline)
    end
  end

  # Whatever a transport reports after the deadline, the caller's request
  # timed out. Bytes may have been written, so the machine still closes.
  defp late(event, deadline) do
    if Deadline.remaining(deadline) == 0, do: :timeout, else: event
  end

  # An expired budget is a timeout. A zero-timeout read would still accept
  # a reply that is already buffered.
  defp recv(link, length, deadline) do
    case Deadline.remaining(deadline) do
      0 -> {:error, :timeout}
      timeout -> link.transport.recv(link.socket, length, timeout)
    end
  end

  # A length of 0 means "everything available" to `recv/3`.
  defp recv_payload(_link, 0, _deadline), do: {:ok, <<>>}
  defp recv_payload(link, size, deadline), do: recv(link, size, deadline)

  defp check_frame_size(size, max) when size > max,
    do: {:error, Error.new(:invalid_frame, :frame_too_large)}

  defp check_frame_size(_size, _max), do: :ok

  defp failure(:timeout), do: :timeout
  defp failure(%Error{reason: :timeout}), do: :timeout
  defp failure(:closed), do: :closed
  defp failure(%Error{reason: :closed}), do: :closed
  defp failure(reason), do: {:error, Error.from_reason(reason)}

  defp upgrade_tls(link, pair_record, deadline) do
    case Deadline.remaining(deadline) do
      0 ->
        {:timeout, link}

      timeout ->
        case link.transport.upgrade_tls(link.socket, pair_record, timeout) do
          {:ok, socket} -> tls_upgraded(%{link | socket: socket}, deadline)
          {:error, reason} -> {tls_failure(reason, deadline), link}
        end
    end
  end

  defp tls_upgraded(link, deadline) do
    if Deadline.remaining(deadline) == 0, do: {:timeout, link}, else: {:tls_upgraded, link}
  end

  defp tls_failure(reason, deadline) do
    cond do
      Deadline.remaining(deadline) == 0 -> :timeout
      deadline != :infinity and tls_timeout?(reason) -> :timeout
      true -> {:tls_failed, tls_detail(reason)}
    end
  end

  defp tls_timeout?(:timeout), do: true
  defp tls_timeout?(%Error{reason: :timeout}), do: true
  defp tls_timeout?(%Error{reason: :tls_failed, detail: :timeout}), do: true
  defp tls_timeout?(_other), do: false

  defp tls_detail(%Error{reason: :tls_failed, detail: detail}), do: detail
  defp tls_detail(other), do: other

  # Cleanup must not mask the result or exception it follows.
  defp close_link(%{transport: transport, socket: socket}, timeout) do
    _ = Transport.close(transport, socket, timeout)
    :ok
  catch
    _kind, _reason -> :ok
  end

  # ---------------------------------------------------------------------------
  # Pair records & helpers
  # ---------------------------------------------------------------------------

  defp session_pair_record(link, opts, deadline) do
    case Keyword.get(opts, :pair_record) do
      nil -> fetch_pair_record(link, deadline)
      explicit -> {:ok, explicit}
    end
  end

  defp wire_pair_record(resolved, opts, deadline, fetch_if_missing?) do
    case Keyword.get(opts, :pair_record) || held_wire_record(resolved) do
      nil when fetch_if_missing? ->
        with {:ok, record} <- fetch_pair_record(link_of(resolved), deadline),
             do: sanitize_wire_pair_record(record)

      nil ->
        {:error, Error.new(:invalid_option, {:pair_record, nil})}

      record ->
        sanitize_wire_pair_record(record)
    end
  end

  # A session authenticated with a `PairRecord` struct holds decoded keys,
  # not the wire fields, so it is treated as holding no wire record.
  defp held_wire_record({:session, %{pair_record: record}})
       when is_map(record) and not is_struct(record),
       do: record

  defp held_wire_record(_resolved), do: nil

  defp link_of({:conn, link}), do: link
  defp link_of({:session, %{link: link}}), do: link

  # Checks the connection first, so a closed one reports `:closed` without
  # a lookup on another socket.
  defp fetch_pair_record(link, deadline) do
    udid = link.device.udid

    with :ok <- ensure_in_step(link, deadline),
         :ok <- unexpired(deadline) do
      if is_binary(udid) and udid != "" and String.valid?(udid) and
           not String.match?(udid, ~r/[\s\p{C}]/u) do
        Usbmux.read_pair_record(
          udid,
          timed([endpoint: link.endpoint, transport: link.transport], deadline)
        )
      else
        {:error, Error.new(:invalid_udid)}
      end
    end
  end

  defp ensure_in_step(link, deadline) do
    case probe(link) do
      :ok ->
        :ok

      {:out_of_step, event} ->
        close_link(link, Deadline.remaining(deadline))
        {:error, if(event == :closed, do: Error.new(:closed), else: elem(event, 1))}
    end
  catch
    kind, reason ->
      close_link(link, Deadline.remaining(deadline))
      :erlang.raise(kind, reason, __STACKTRACE__)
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

  defp timed(opts, deadline), do: Keyword.put(opts, :timeout, Deadline.remaining(deadline))

  defp fetch_timeout!(opts), do: Options.fetch_timeout!(opts, @default_timeout)
end
