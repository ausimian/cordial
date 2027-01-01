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
  @default_close_timeout 5_000
  @cleanup_timeout 1_000
  @messaging_protocol_version 7
  @remote_xpc_version_flags 0x0100_0000_0000_0006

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
    * `:mtu` — requested `CDTunnel` MTU in bytes (`1_280..65_575`, default `4_096`).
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
end

defimpl Inspect, for: Cordial.RSD do
  use Cordial.Boundary, classify_to: Cordial

  def inspect(rsd, _opts) do
    status = if Cordial.RSD.alive?(rsd), do: "open", else: "closed"
    "#Cordial.RSD<#{status}>"
  end
end
