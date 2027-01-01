defmodule Cordial.RSD do
  @moduledoc """
  Remote Service Discovery (RSD) client over an iOS 17.4+ `CoreDeviceProxy`
  tunnel.

  `open/2` opens a consumer-owned `CoreDeviceProxy` tunnel and synchronously
  runs the initial RemoteXPC discovery handshake in the calling process under a
  single absolute `:timeout` deadline, returning an opaque node-local
  `Cordial.RSD` handle. Use `with_tunnel/3` for scoped work that always closes
  the tunnel on return, `raise`, `throw`, or `exit`.

  ## Ownership & Lifetime

  A `Cordial.RSD` handle is node-local and backed by an unlinked `:temporary`
  tunnel worker under `:cordial`'s internal supervision tree. The worker
  monitors its owning process (`self()` on `open/2`, transferable via
  `controlling_process/2`) and tears down the tunnel and userspace network
  stack automatically if the owner exits, the device disconnects, `close/1` is
  called, or `:cordial` stops. Opening a tunnel when `:cordial` is not started
  closes setup resources and exits with `:noproc`.

  ## Caching & Concurrent Refresh Semantics

  Initial discovery and `refresh/2` run synchronously in the calling process
  over a short-lived passive connection to the device's RSD port, leaving the
  tunnel worker free to relay IPv6 packets throughout discovery and refresh:

    * `services/1` and `info/1` return the cached last good directory and raw
      peer metadata immediately without waiting for an in-flight `refresh/2`.
    * `refresh/2` reuses the handle's stable per-tunnel peer UUID over the same
      tunnel. Concurrent `refresh/2` calls are **serialized in FIFO order**: at
      most one RemoteXPC discovery handshake runs at a time, while other
      callers wait up to their own `:timeout` deadline for the refresh lease.
      If a waiter's deadline expires before acquiring the lease, it returns
      `{:error, %Cordial.Error{reason: :timeout}}` without cancelling the
      active refresh. If the active refresher fails or exits, the last good
      cached directory is preserved and the next waiting refresher proceeds.
    * Calling `close/1` while a refresh is in progress tears down the tunnel,
      unblocks queued refresh waiters with `{:error, %Cordial.Error{reason: :closed}}`,
      and closes the active discovery socket promptly.

  ## Opening Advertised Services & High-Level Clients

  Use `open_service/2,3` or scoped `with_service/3,4` to open a supported
  service from the live tunnel's current directory as a passive, caller-owned
  `%Cordial.Channel{}`. High-level clients that wrap a channel compose directly
  without broadening `Cordial.target()`:

      Cordial.RSD.with_tunnel(device, fn rsd ->
        Cordial.RSD.with_service(rsd, "com.apple.afc.shim.remote", fn channel ->
          afc = Cordial.AFC.from_channel(channel)

          with {:ok, entries} <- Cordial.AFC.list_dir(afc, "/"),
               {:ok, info} <- Cordial.AFC.stat(afc, "/DCIM"),
               {:ok, bytes} <- Cordial.AFC.read_file(afc, "/hello.txt", max_bytes: 65_536) do
            {:ok, %{entries: entries, dcim: info.type, bytes: bytes}}
          end
        end)
      end)

  Closing a service channel closes only that TCP stream and leaves the RSD
  tunnel open for further service opens and `refresh/2` calls. Closing the RSD
  tunnel (or losing the tunnel's owning process) tears down the underlying
  userspace network stack and closes any live service channels opened over it.
  Service channel ownership is independent of the tunnel owner and can be
  transferred with `Cordial.Channel.controlling_process/2`.

  ### Supported vs Rejected Service Modes

  The `CoreDeviceProxy` channel itself is already encrypted over `lockdownd`
  TLS. `open_service/3` inspects each advertised service's descriptor before
  opening a socket and enforces the following contract:

    * **Supported — raw TCP services:** non-RemoteXPC services
      (`uses_remote_xpc?: false`, `"UsesRemoteXPC"` absent or `false`) with no
      extra socket-layer encryption/TLS flags or unsupported transport/protocol
      requirements connect directly over the tunnel and return a passive
      `%Cordial.Channel{ssl?: false}`.
    * **Supported — lockdown shim services (`*.shim.remote`):** services whose
      advertised name ends with `".shim.remote"` (such as
      `"com.apple.afc.shim.remote"`) meet the same property requirements and
      additionally complete the two-reply length-prefixed plist `RSDCheckin`
      (`ProtocolVersion: "2"`) / `StartService` negotiation within `:timeout`
      before returning the passive `%Cordial.Channel{}` ready for the service's
      native protocol.
    * **Rejected (`{:error, %Cordial.Error{reason: :unsupported_service}}`):**
      * RemoteXPC services (`"UsesRemoteXPC" => true` or non-boolean
        `"UsesRemoteXPC"`).
      * Services requiring extra socket-layer encryption or TLS
        (`"EncryptSocketData"`, `"EnableServiceSSL"`, `"RequiresEncryption"`,
        `"RequiresSSL"`, `"RequiresTLS"`, `"UsesEncryption"`, `"UseTLS"`,
        `"UseSSL"`, or `"EnableSSL"` set to `true` or a non-boolean value,
        including `"EnableServiceSSL" => true` during `RSDCheckin`).
      * Services advertising non-TCP/non-raw transports or protocols
        (`"Transport"`, `"TransportType"`, `"SocketType"`, `"Protocol"`, or
        `"ProtocolType"` other than plain TCP/stream/raw/lockdown) or
        unsupported pairing negotiation (`"RequiresPairing"`,
        `"RequiresRemotePairing"`).

  ## Optional Dependency

  RSD tunnels require the optional `:smolnet` dependency
  (`{:smolnet, "~> 0.8"}`). When `:smolnet` is not installed, `open/2` and
  `with_tunnel/3` still validate targets, options, endpoints, and routes before
  returning `{:error, %Cordial.Error{reason: :tunnel_error, detail: :smolnet_unavailable}}`.
  """

  @compile {:no_warn_undefined, [SmolNet]}

  alias Cordial.{Channel, Deadline, Device, Error, Lockdown, Options, Session, Usbmux}
  alias Cordial.RSD.{RemoteXPC, Service, Tunnel}
  alias Cordial.Transport.SmolNet, as: SmolNetTransport

  @default_timeout 10_000
  @default_service_timeout 5_000
  @default_close_timeout 5_000
  @cleanup_timeout 1_000
  @messaging_protocol_version 7
  @remote_xpc_version_flags 0x0100_0000_0000_0006
  @shim_suffix ".shim.remote"
  @rsd_checkin_request %{
    "Label" => "Cordial",
    "ProtocolVersion" => "2",
    "Request" => "RSDCheckin"
  }
  @encryption_flag_keys [
    "EncryptSocketData",
    "EnableServiceSSL",
    "RequiresEncryption",
    "RequiresSSL",
    "RequiresTLS",
    "UsesEncryption",
    "UseTLS",
    "UseSSL",
    "EnableSSL"
  ]
  @transport_keys ["Transport", "TransportType", "SocketType"]
  @protocol_keys ["Protocol", "ProtocolType"]
  @negotiation_flag_keys ["RequiresPairing", "RequiresRemotePairing"]
  @allowed_transports ["tcp", "stream", "raw"]
  @allowed_protocols ["tcp", "raw", "lockdown"]

  @opaque t :: %__MODULE__{
            tunnel: Tunnel.t(),
            uuid: <<_::128>>,
            send_handshake?: boolean()
          }

  @enforce_keys [:tunnel, :uuid, :send_handshake?]
  defstruct [:tunnel, :uuid, :send_handshake?]

  # ---------------------------------------------------------------------------
  # Lifecycle API
  # ---------------------------------------------------------------------------

  @doc """
  Opens a `CoreDeviceProxy` tunnel to `target` (`%Cordial.Device{}`, UDID, or a
  borrowed `Cordial.Session`) and performs initial RemoteXPC service discovery
  under a single `:timeout` deadline.

  A borrowed `Cordial.Session` stays open after `open/2` returns and may be
  reused across repeated opens. An unauthenticated `Cordial.Lockdown.Conn`
  returns `{:error, %Cordial.Error{reason: :not_authenticated}}`.

  ## Options

    * `:timeout` — overall bring-up and discovery deadline in milliseconds or
      `:infinity` (default `10_000`).
    * `:mtu` — largest tunnel MTU to request in bytes (`1_280..65_535`, default
      `65_535`). The device may answer with a smaller value, which the tunnel
      then uses.
    * `:uuid` — optional 16-byte peer UUID for the client RSD handshake
      (defaults to 16 random bytes, reused on `refresh/2`).
    * `:handshake` — whether to send the client RSD `"Handshake"` dictionary
      before reading peer info (default `true`).
    * `:endpoint`, `:transport`, `:pair_record` — route and TLS options
      (for `%Cordial.Device{}` and UDID targets, `:host_id`, `:system_buid`,
      and `:max_frame_size` are also accepted).
  """
  @spec open(Cordial.target(), keyword()) :: {:ok, t()} | {:error, Error.t()}
  def open(target, opts \\ []) do
    case classify_and_validate!(target, opts) do
      {:error, _} = err ->
        err

      {:ok, kind, validated_opts} ->
        cfg = extract_config(kind, validated_opts)

        with :ok <- ensure_smolnet_available() do
          open_and_discover(target, cfg)
        end
    end
  end

  @doc """
  Opens an RSD tunnel with `open/2`, invokes `fun.(rsd)` in the calling
  process, and closes the tunnel in an `after` block when the callback returns,
  raises, throws, or exits.

  If setup fails, `fun` is skipped and `{:error, %Cordial.Error{}}` is
  returned. A borrowed `Cordial.Session` stays open. The `:timeout` option
  covers setup and initial discovery only; pass `:timeout` separately to
  `refresh/2` inside the callback.
  """
  @spec with_tunnel(Cordial.target(), (t() -> result)) :: result | {:error, Error.t()}
        when result: term()
  @spec with_tunnel(Cordial.target(), keyword(), (t() -> result)) ::
          result | {:error, Error.t()}
        when result: term()
  def with_tunnel(target, opts \\ [], fun) when is_function(fun, 1) do
    with {:ok, rsd} <- open(target, opts) do
      try do
        fun.(rsd)
      after
        close(rsd)
      end
    end
  end

  @doc """
  Closes the RSD handle and tears down its underlying tunnel and network stack.
  Repeated calls are safe and idempotent.
  """
  @spec close(t(), timeout()) :: :ok
  def close(rsd, timeout \\ @default_close_timeout) do
    validate_handle!(rsd)
    valid_timeout = Options.timeout!(timeout)
    Tunnel.stop_or_kill(rsd.tunnel, valid_timeout)
  end

  @doc """
  Transfers ownership of `rsd` to `pid` on the local node, so the tunnel stays
  alive for `pid`'s lifetime instead of the current owner's.

  Only the current owning process may transfer ownership. Returns
  `{:error, %Cordial.Error{reason: :invalid_state, detail: :not_owner}}` if
  called by another process, or `{:error, %Cordial.Error{reason: :closed}}` if
  the handle is closed or `pid` is not alive.
  """
  @spec controlling_process(t(), pid()) :: :ok | {:error, Error.t()}
  def controlling_process(rsd, pid) do
    validate_handle!(rsd)

    unless is_pid(pid) and node(pid) == node() do
      raise ArgumentError, "expected a local pid"
    end

    Tunnel.controlling_process(rsd.tunnel, pid)
  end

  @doc false
  @spec alive?(t()) :: boolean()
  def alive?(%__MODULE__{tunnel: tunnel}), do: Tunnel.alive?(tunnel)

  # ---------------------------------------------------------------------------
  # Discovery & Query API
  # ---------------------------------------------------------------------------

  @doc """
  Returns the cached RSD service directory as a map of
  `service_name => %Cordial.RSD.Service{}`.

  Reads the cached snapshot without performing device I/O and without blocking
  on an in-flight `refresh/2`. Returns
  `{:error, %Cordial.Error{reason: :closed}}` if the handle is closed.
  """
  @spec services(t()) :: {:ok, %{String.t() => Service.t()}} | {:error, Error.t()}
  def services(rsd) do
    validate_handle!(rsd)

    with {:ok, %{services: services}} <- Tunnel.get_directory(rsd.tunnel) do
      {:ok, services}
    end
  end

  @doc """
  Returns the raw peer-info metadata dictionary from the last successful RSD
  discovery handshake (including `"Properties"`, `"Services"`, and any
  top-level fields).

  Reads the cached snapshot without performing device I/O and without blocking
  on an in-flight `refresh/2`. Returns
  `{:error, %Cordial.Error{reason: :closed}}` if the handle is closed.
  """
  @spec info(t()) :: {:ok, map()} | {:error, Error.t()}
  def info(rsd) do
    validate_handle!(rsd)

    with {:ok, %{info: peer_info}} <- Tunnel.get_directory(rsd.tunnel) do
      {:ok, peer_info}
    end
  end

  @doc """
  Re-fetches the RSD service directory over the live tunnel using the handle's
  stable per-tunnel peer UUID, updating the cache on success and preserving the
  last good directory on failure.

  Concurrent calls are serialized in FIFO order; each caller carries its own
  absolute `:timeout` deadline across lease acquisition, connection, handshake,
  and cleanup.

  ## Options

    * `:timeout` — overall refresh deadline in milliseconds or `:infinity`
      (default `10_000`).
  """
  @spec refresh(t(), keyword()) :: {:ok, %{String.t() => Service.t()}} | {:error, Error.t()}
  def refresh(rsd, opts \\ []) do
    validate_handle!(rsd)
    timeout = Options.fetch_timeout!(opts, @default_timeout)
    deadline = Deadline.new(timeout)

    cond do
      not Tunnel.alive?(rsd.tunnel) ->
        {:error, Error.new(:closed)}

      Deadline.remaining(deadline) == 0 ->
        {:error, Error.new(:timeout)}

      true ->
        run_serialized_refresh(rsd, deadline)
    end
  end

  @doc """
  Opens an advertised service `service_name` from `rsd`'s live directory and
  returns a passive, caller-owned `%Cordial.Channel{}`.

  Looks up `service_name` in the tunnel's current cached directory (reflecting
  the latest successful `refresh/2`), validates protocol and encryption
  requirements before connecting, opens a TCP stream over the encrypted
  `CoreDeviceProxy` tunnel, and for `*.shim.remote` lockdown shim services
  completes the `RSDCheckin` / `StartService` plist handshake within `:timeout`.

  Closing the returned `%Cordial.Channel{}` closes only that service connection
  and leaves `rsd` open. Closing `rsd` (or exiting the tunnel's owning process)
  tears down the underlying stack and closes live service channels.

  ## Options

    * `:timeout` — setup deadline covering directory lookup, TCP connection,
      and any shim `RSDCheckin` negotiation in milliseconds or `:infinity`
      (default `5_000`).

  ## Errors

    * `{:error, %Cordial.Error{reason: :closed}}` — the RSD tunnel is closed.
    * `{:error, %Cordial.Error{reason: :service_not_found, detail: service_name}}`
      — `service_name` is not advertised in the current directory.
    * `{:error, %Cordial.Error{reason: :unsupported_service, detail: detail}}` —
      the service requires RemoteXPC, extra socket-layer encryption/TLS, or an
      unsupported transport, protocol, or pairing mode.
    * `{:error, %Cordial.Error{reason: :rsd_error, detail: {:checkin_failed, reason}}}`
      — a `*.shim.remote` service returned an error during `RSDCheckin`.
    * `{:error, %Cordial.Error{reason: :timeout | :transport_error | :invalid_frame}}`
      — connection or shim negotiation timed out or failed.
  """
  @spec open_service(t(), String.t(), keyword()) :: {:ok, Channel.t()} | {:error, Error.t()}
  def open_service(rsd, service_name, opts \\ []) do
    validate_handle!(rsd)
    validate_service_name!(service_name)

    timeout =
      opts
      |> Options.validate!(:rsd_service)
      |> Keyword.get(:timeout, @default_service_timeout)

    deadline = Deadline.new(timeout)

    cond do
      not Tunnel.alive?(rsd.tunnel) ->
        {:error, Error.new(:closed)}

      Deadline.remaining(deadline) == 0 ->
        {:error, Error.new(:timeout)}

      true ->
        do_open_service(rsd, service_name, deadline)
    end
  end

  @doc """
  Opens an advertised RSD service with `open_service/3`, invokes
  `fun.(channel)` in the calling process, and closes the channel in an `after`
  block when the callback returns, raises, throws, or exits.

  The RSD tunnel itself remains open after `with_service/3,4` returns. If setup
  fails, `fun` is skipped and `{:error, %Cordial.Error{}}` is returned. The
  `:timeout` option covers service setup only; pass timeouts separately to
  operations inside the callback.
  """
  @spec with_service(t(), String.t(), (Channel.t() -> result)) ::
          result | {:error, Error.t()}
        when result: term()
  @spec with_service(t(), String.t(), keyword(), (Channel.t() -> result)) ::
          result | {:error, Error.t()}
        when result: term()
  def with_service(rsd, service_name, opts \\ [], fun) when is_function(fun, 1) do
    with {:ok, channel} <- open_service(rsd, service_name, opts) do
      try do
        fun.(channel)
      after
        Channel.close(channel)
      end
    end
  end

  # ---------------------------------------------------------------------------
  # Setup & refresh internals
  # ---------------------------------------------------------------------------

  defp open_and_discover(target, cfg) do
    deadline = Deadline.new(cfg.timeout)

    case Deadline.remaining(deadline) do
      0 ->
        {:error, Error.new(:timeout)}

      remaining ->
        tunnel_opts =
          cfg.tunnel_opts
          |> Keyword.put(:timeout, remaining)
          |> Keyword.put(:consumer, self())

        with {:ok, %Tunnel{} = tunnel} <- Tunnel.open(target, tunnel_opts) do
          initialize_directory(tunnel, cfg, deadline)
        end
    end
  end

  defp initialize_directory(tunnel, cfg, deadline) do
    with {:ok, peer_info, services} <-
           discover_directory(tunnel, cfg.uuid, cfg.send_handshake?, deadline),
         {:ok, remaining} <- check_unexpired(deadline),
         :ok <- Tunnel.set_directory(tunnel, peer_info, services, remaining) do
      {:ok,
       %__MODULE__{
         tunnel: tunnel,
         uuid: cfg.uuid,
         send_handshake?: cfg.send_handshake?
       }}
    else
      {:error, _} = err ->
        :ok = Tunnel.stop_or_kill(tunnel, cleanup_timeout(deadline))
        err
    end
  catch
    kind, reason ->
      :ok = Tunnel.stop_or_kill(tunnel, cleanup_timeout(deadline))
      :erlang.raise(kind, reason, __STACKTRACE__)
  end

  defp cleanup_timeout(deadline) do
    case Deadline.remaining(deadline) do
      :infinity -> @cleanup_timeout
      remaining -> min(remaining, @cleanup_timeout)
    end
  end

  defp run_serialized_refresh(%__MODULE__{tunnel: tunnel} = rsd, deadline) do
    lease_ref = make_ref()

    with :ok <- Tunnel.acquire_refresh(tunnel, lease_ref, Deadline.remaining(deadline)) do
      refresh_with_lease(rsd, lease_ref, deadline)
    end
  end

  defp refresh_with_lease(%__MODULE__{tunnel: tunnel} = rsd, lease_ref, deadline) do
    with {:ok, peer_info, services} <-
           discover_directory(tunnel, rsd.uuid, rsd.send_handshake?, deadline),
         {:ok, remaining} <- check_unexpired(deadline),
         :ok <- Tunnel.commit_refresh(tunnel, lease_ref, peer_info, services, remaining) do
      {:ok, services}
    else
      {:error, _} = err ->
        Tunnel.release_refresh(tunnel, lease_ref)
        err
    end
  catch
    kind, reason ->
      Tunnel.release_refresh(tunnel, lease_ref)
      :erlang.raise(kind, reason, __STACKTRACE__)
  end

  defp discover_directory(%Tunnel{} = tunnel, uuid, send_handshake?, deadline) do
    client_dict = if send_handshake?, do: client_handshake_dict(uuid), else: nil

    with {:ok, remaining} <- check_unexpired(deadline),
         {:ok, %Channel{} = channel} <- Tunnel.connect(tunnel, tunnel.rsd_port, remaining),
         {:ok, peer_info} <- RemoteXPC.discover(channel, client_dict, deadline) do
      parse_directory(peer_info)
    end
  end

  defp check_unexpired(deadline) do
    case Deadline.remaining(deadline) do
      0 -> {:error, Error.new(:timeout)}
      remaining -> {:ok, remaining}
    end
  end

  defp client_handshake_dict(<<_::binary-size(16)>> = uuid) do
    %{
      "MessageType" => "Handshake",
      "MessagingProtocolVersion" => {:unsigned, @messaging_protocol_version},
      "UUID" => {:uuid, uuid},
      "Properties" => %{
        "RemoteXPCVersionFlags" => {:unsigned, @remote_xpc_version_flags},
        "SensitivePropertiesVisible" => true
      },
      "Services" => %{}
    }
  end

  defp parse_directory(peer_info) when is_map(peer_info) do
    case Map.get(peer_info, "Services") do
      raw_services when is_map(raw_services) ->
        {:ok, peer_info, collect_services(raw_services)}

      other ->
        {:error, Error.new(:rsd_error, {:missing_services_catalogue, other})}
    end
  end

  defp collect_services(raw_services) do
    Enum.reduce(raw_services, %{}, fn {name, entry}, acc ->
      case Service.from_wire(name, entry) do
        {:ok, %Service{} = service} -> Map.put(acc, name, service)
        {:error, _malformed} -> acc
      end
    end)
  end

  # ---------------------------------------------------------------------------
  # Service opening, mode enforcement & RSDCheckin negotiation
  # ---------------------------------------------------------------------------

  defp do_open_service(%__MODULE__{tunnel: tunnel}, service_name, deadline) do
    with {:ok, remaining} <- check_unexpired(deadline),
         {:ok, %Service{} = service} <- Tunnel.lookup_service(tunnel, service_name, remaining),
         :ok <- validate_service_support(service),
         {:ok, remaining} <- check_unexpired(deadline),
         {:ok, %Channel{} = channel} <- Tunnel.connect(tunnel, service.port, remaining) do
      maybe_negotiate_service(channel, service, deadline)
    end
  end

  defp validate_service_support(%Service{} = service) do
    with :ok <- check_remote_xpc(service),
         :ok <- check_encryption_flags(service),
         :ok <- check_transport_and_protocol(service) do
      check_negotiation_flags(service)
    end
  end

  defp check_remote_xpc(%Service{name: name, uses_remote_xpc?: true}) do
    {:error, Error.new(:unsupported_service, {:remote_xpc, name})}
  end

  defp check_remote_xpc(%Service{name: name, properties: props, raw: raw}) do
    check_maps([props, raw], "UsesRemoteXPC", fn
      false ->
        :ok

      true ->
        {:error, Error.new(:unsupported_service, {:remote_xpc, name})}

      _other ->
        {:error, Error.new(:unsupported_service, {:unsupported_property, name, "UsesRemoteXPC"})}
    end)
  end

  defp check_encryption_flags(%Service{name: name, properties: props, raw: raw}) do
    maps = [props, raw]

    Enum.reduce_while(@encryption_flag_keys, :ok, fn key, :ok ->
      case check_maps(maps, key, &validate_false_flag(&1, {:encryption_required, name, key})) do
        :ok -> {:cont, :ok}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp check_transport_and_protocol(%Service{name: name, properties: props, raw: raw}) do
    maps = [props, raw]

    with :ok <-
           check_string_allowlist(
             maps,
             @transport_keys,
             @allowed_transports,
             &{:unsupported_transport, name, &1}
           ) do
      check_string_allowlist(
        maps,
        @protocol_keys,
        @allowed_protocols,
        &{:unsupported_protocol, name, &1}
      )
    end
  end

  defp check_negotiation_flags(%Service{name: name, properties: props, raw: raw}) do
    maps = [props, raw]

    Enum.reduce_while(@negotiation_flag_keys, :ok, fn key, :ok ->
      case check_maps(maps, key, &validate_false_flag(&1, {:unsupported_negotiation, name, key})) do
        :ok -> {:cont, :ok}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp check_string_allowlist(maps, keys, allowed, detail_fun) do
    Enum.reduce_while(keys, :ok, fn key, :ok ->
      case check_maps(maps, key, &validate_allowed_string(&1, allowed, detail_fun.(key))) do
        :ok -> {:cont, :ok}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp check_maps(maps, key, validator) do
    Enum.reduce_while(maps, :ok, fn map, :ok ->
      check_map_key(map, key, validator)
    end)
  end

  defp check_map_key(map, key, validator) do
    case Map.fetch(map, key) do
      :error -> {:cont, :ok}
      {:ok, value} -> map_key_result(validator.(value))
    end
  end

  defp map_key_result(:ok), do: {:cont, :ok}
  defp map_key_result({:error, _} = err), do: {:halt, err}

  defp validate_false_flag(false, _detail), do: :ok
  defp validate_false_flag(_other, detail), do: {:error, Error.new(:unsupported_service, detail)}

  defp validate_allowed_string(value, allowed, detail) when is_binary(value) do
    if String.valid?(value) and String.downcase(value) in allowed do
      :ok
    else
      {:error, Error.new(:unsupported_service, detail)}
    end
  end

  defp validate_allowed_string(_other, _allowed, detail) do
    {:error, Error.new(:unsupported_service, detail)}
  end

  defp maybe_negotiate_service(channel, %Service{name: name}, deadline) do
    if String.ends_with?(name, @shim_suffix) do
      Channel.close_on_error(channel, fn ->
        perform_rsd_checkin(channel, name, deadline)
      end)
    else
      {:ok, channel}
    end
  end

  defp perform_rsd_checkin(channel, service_name, deadline) do
    with {:ok, remaining} <- check_unexpired(deadline),
         {:ok, checkin_reply} <- Channel.request_plist(channel, @rsd_checkin_request, remaining),
         :ok <- validate_checkin_reply(checkin_reply, service_name, "RSDCheckin"),
         {:ok, remaining} <- check_unexpired(deadline),
         {:ok, start_reply} <- Channel.recv_plist(channel, remaining),
         :ok <- validate_checkin_reply(start_reply, service_name, "StartService") do
      {:ok, channel}
    end
  end

  defp validate_checkin_reply(%{"Error" => reason}, _service_name, _expected)
       when not is_nil(reason) do
    {:error, Error.new(:rsd_error, {:checkin_failed, reason})}
  end

  defp validate_checkin_reply(%{"EnableServiceSSL" => val}, service_name, _expected)
       when val != false do
    {:error,
     Error.new(:unsupported_service, {:encryption_required, service_name, "EnableServiceSSL"})}
  end

  defp validate_checkin_reply(%{"Request" => expected}, _service_name, expected), do: :ok

  defp validate_checkin_reply(_other, _service_name, _expected) do
    {:error, Error.new(:invalid_frame, :unexpected_rsd_checkin_reply)}
  end

  # ---------------------------------------------------------------------------
  # Validation helpers
  # ---------------------------------------------------------------------------

  defp classify_and_validate!(%Device{id: id} = device, opts)
       when is_integer(id) and id >= 0 do
    validated =
      opts
      |> Options.validate!(:rsd_open_ephemeral)
      |> then(&Usbmux.bind_route!(device, &1))
      |> Options.validate_endpoint!()

    {:ok, :ephemeral, validated}
  end

  defp classify_and_validate!(udid, opts) when is_binary(udid) do
    validated =
      opts
      |> Options.validate!(:rsd_open_ephemeral)
      |> Options.validate_endpoint!()

    {:ok, :ephemeral, validated}
  end

  defp classify_and_validate!(target, opts) do
    case Session.fetch(target) do
      {:ok, %{link: link}} ->
        validated = Options.validate!(opts, :rsd_open_service)
        Usbmux.validate_route!(link, validated)
        {:ok, :service, validated}

      :error ->
        case Lockdown.Conn.fetch(target) do
          {:ok, link} ->
            validated = Options.validate!(opts, :rsd_open_service)
            Usbmux.validate_route!(link, validated)
            {:error, Error.new(:not_authenticated)}

          :error ->
            raise ArgumentError, "invalid target"
        end
    end
  end

  defp extract_config(kind, opts) do
    tunnel_schema = if kind == :ephemeral, do: :rsd_tunnel_ephemeral, else: :rsd_tunnel_service

    %{
      timeout: Keyword.get(opts, :timeout, @default_timeout),
      uuid: Keyword.get_lazy(opts, :uuid, fn -> :crypto.strong_rand_bytes(16) end),
      send_handshake?: Keyword.get(opts, :handshake, true),
      tunnel_opts: Options.take(opts, tunnel_schema)
    }
  end

  defp ensure_smolnet_available do
    cond do
      not SmolNetTransport.available?() ->
        {:error, Error.new(:tunnel_error, :smolnet_unavailable)}

      Process.whereis(SmolNet.Supervisor) == nil ->
        {:error, Error.new(:tunnel_error, :smolnet_not_started)}

      true ->
        :ok
    end
  end

  defp validate_handle!(%__MODULE__{}), do: :ok
  defp validate_handle!(_other), do: raise(ArgumentError, "expected a %Cordial.RSD{}")

  defp validate_service_name!(name) when is_binary(name) and byte_size(name) > 0 do
    if String.valid?(name) do
      :ok
    else
      raise ArgumentError, "invalid service name"
    end
  end

  defp validate_service_name!(_other), do: raise(ArgumentError, "invalid service name")
end

defimpl Inspect, for: Cordial.RSD do
  use Cordial.Boundary, classify_to: Cordial

  def inspect(rsd, _opts) do
    status = if Cordial.RSD.alive?(rsd), do: "open", else: "closed"
    "#Cordial.RSD<#{status}>"
  end
end
