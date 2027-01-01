defmodule Cordial do
  @moduledoc """
  Elixir library for controlling iOS devices via `usbmuxd` and `lockdownd`,
  backed by ExUnit tests and Lean 4 formal proofs via Lynx.

  Provides stateless `usbmuxd` discovery (`devices/1`, `device/2`,
  `read_buid/1`, `read_pair_record/2`), scoped authenticated `lockdownd`
  sessions (`with_session/3`), raw TCP port forwarding (`connect/3`), and
  scoped or long-lived `lockdownd` services (`with_service/4`, `open_service/3`).

  ## Options

  Pass a keyword list. Unknown keys and malformed options raise
  `ArgumentError` before setup. For duplicate keys the first value wins,
  including for route selection. Validation messages omit option values.

  Discovery and raw tunnels accept the options of `devices/1`.
  For a device or UDID, `with_session/3`, `with_service/4` and `open_service/3`
  accept the options of `Cordial.Lockdown.connect/2`, plus `:pair_record`,
  `:host_id` and `:system_buid` for `Cordial.Lockdown.start_session/2`.

  For a `Cordial.Session`, pass only `:timeout` and matching `:endpoint`
  or `:transport` values, since the session supplies the route. Service calls
  also accept `:pair_record` for TLS on the new channel and default to the
  record the session authenticated with.

  ## Resource ownership and lifetime

  Cordial exposes three lifetime models depending on the resource:

    * **Caller-owned values (`Cordial.Lockdown.Conn`, `Cordial.Session`,
      `Cordial.Channel`, `Cordial.AFC`, `Cordial.AFC.File`, and `with_*`
      helpers)** — connections, sessions, channels and AFC clients are values
      wrapping passive sockets owned by the process that opened them, with no
      worker process behind them. Scoped helpers (`with_session/3`,
      `with_service/4`, `Cordial.Lockdown.with_connection/3`,
      `Cordial.AFC.with_client/3`, `Cordial.AFC.with_file/4`) close resources
      acquired for the callback on return or exit, and `with_service/4` /
      `Cordial.AFC.with_client/3` leave a borrowed `Cordial.Session` open. A
      function that accepts a `Cordial.Session` issues a request on it, so call
      it from the process using the session and not while another request on it
      is in flight. Transfer socket ownership with the value's
      `controlling_process/2` when handing it to another process.
    * **Library-supervised, consumer-owned workers (`Cordial.Syslog.open/3`,
      `Cordial.Syslog.stream/2`, `Cordial.Syslog.with_stream/3`,
      `Cordial.RSD.open/2`, `Cordial.RSD.with_tunnel/3`)** — syslog and RSD
      tunnel workers run unlinked with `restart: :temporary` under `:cordial`'s
      internal supervision tree. Opening a worker when the `:cordial`
      application is not started closes setup resources and exits with
      `:noproc`. Each worker monitors its consumer/owner (`:into` for
      `Syslog.open/3`, defaulting to `self()`; the calling process for
      `Syslog.stream/2`, `Syslog.with_stream/3`, `RSD.open/2`, and
      `RSD.with_tunnel/3`, transferable via `RSD.controlling_process/2`) and
      stops automatically if that owner exits. `with_stream/3` and
      `with_tunnel/3` clean up when the callback finishes. Stopping `:cordial`
      terminates running workers, closes their device sockets and userspace
      stacks (closing any live RSD service channels), and notifies push
      consumers with `{tag, :closed}` (ending pull streams cleanly). The
      internal supervisor layout is not part of the public API.
    * **Hotplug monitors (`Cordial.Monitor`, `Cordial.Monitor.Supervisor`)** —
      opt-in via `config :cordial, :monitor` (off by default, starting a
      reconnecting `Cordial.Monitor.Supervisor` under `Cordial.Supervisor`), or
      added to your own supervision tree via `Cordial.Monitor.child_spec/1`
      (one-shot by default, or reconnecting with `reconnect: true | keyword()`).
      Direct `Cordial.Monitor.start_link/1` starts a one-shot monitor linked to
      the caller.

  Use device attachments, sessions, channels and service workers on the
  BEAM node that created them. Serialising or sharing these resources across
  nodes is unsupported. For fresh discovery, pass the UDID and select the
  intended usbmuxd endpoint. Remote daemons over TCP are supported.
  """

  use Cordial.Boundary,
    deps: [
      Cordial.Error,
      Cordial.Device,
      Cordial.Wire,
      Cordial.Machine,
      Cordial.Transport,
      Cordial.Transport.PairRecord,
      Cordial.Transport.SmolNet,
      Cordial.Transport.Socket,
      Cordial.Codec,
      Cordial.Server
    ],
    exports: :all

  alias Cordial.{Channel, Deadline, Device, Error, Lockdown, Options, Session, Usbmux}

  @default_timeout 5_000
  @cleanup_timeout 2_000

  @typedoc """
  Polymorphic device target accepted by high-level Cordial operations:

    * `%Cordial.Device{}` — reuses the originating endpoint and transport
      without another `ListDevices` round-trip. Conflicting options raise.
    * `udid :: String.t()` — resolved via `usbmuxd`.
    * `session :: Cordial.Session.t()` — an authenticated session, which the
      operation leaves open.
  """
  @type target :: Device.t() | String.t() | Session.t()

  # ---------------------------------------------------------------------------
  # Discovery & usbmuxd metadata
  # ---------------------------------------------------------------------------

  @doc """
  Lists all iOS devices currently attached to `usbmuxd`.

  ## Options

    * `:endpoint` — `usbmuxd` endpoint (default `{:local, "/var/run/usbmuxd"}`).
    * `:timeout` — timeout in milliseconds or `:infinity` (default `5_000`).
    * `:max_frame_size` — maximum usbmuxd frame size in bytes (default 16 MiB).
    * `:transport` — optional `Cordial.Transport` module (default `Cordial.Transport.Socket`).
  """
  @spec devices(keyword()) :: {:ok, [Device.t()]} | {:error, Error.t()}
  def devices(opts \\ []) do
    Usbmux.list_devices(opts)
  end

  @doc """
  Looks up a single attached device by `udid` via `usbmuxd`.

  When a device is attached over both USB and Wi-Fi/network, USB is preferred.
  Returns `{:error, %Cordial.Error{reason: :device_not_found}}` if no matching
  device is attached.
  """
  @spec device(String.t(), keyword()) :: {:ok, Device.t()} | {:error, Error.t()}
  def device(udid, opts \\ []) do
    Usbmux.device(udid, opts)
  end

  @doc """
  Reads the host `SystemBUID` from `usbmuxd` (`ReadBUID`).
  """
  @spec read_buid(keyword()) :: {:ok, String.t()} | {:error, Error.t()}
  def read_buid(opts \\ []) do
    Usbmux.read_buid(opts)
  end

  @doc """
  Reads and decodes the stored `usbmuxd` pair record plist for `udid`
  (`ReadPairRecord`).

  Returns `{:error, %Cordial.Error{reason: :pair_record_not_found, detail: udid}}`
  when no pair record exists for `udid`.
  """
  @spec read_pair_record(String.t(), keyword()) :: {:ok, map()} | {:error, Error.t()}
  def read_pair_record(udid, opts \\ []) do
    Usbmux.read_pair_record(udid, opts)
  end

  # ---------------------------------------------------------------------------
  # Scoped authenticated lockdown session
  # ---------------------------------------------------------------------------

  @doc """
  Runs `fun.(session)` with a fresh authenticated `Cordial.Session` on
  `target` (a `%Cordial.Device{}` or UDID).

  Connects to `lockdownd`, starts a session via `StartSession` (upgrading to
  TLS when the device asks for it) and invokes `fun.(session)` in the calling
  process. On return or exception it sends a best-effort `StopSession`
  (bounded by the remaining `:timeout` budget, capped at 2 seconds) and
  closes the socket. If setup fails, the socket is still closed.
  Automatic pair record lookup returns an `:invalid_udid` error when the
  device has no usable UDID. Supply `:pair_record` to use an ID-only device.

  The session is closed when the callback finishes, so a copy kept beyond
  it returns `:closed` errors. To keep a session for longer, use
  `Cordial.Lockdown.connect/2` and `Cordial.Lockdown.start_session/2`.
  """
  @spec with_session(Device.t() | String.t(), (Session.t() -> result)) ::
          result | {:error, Error.t()}
        when result: term()
  def with_session(target, fun) when is_function(fun, 1) do
    with_session(target, [], fun)
  end

  @spec with_session(Device.t() | String.t(), keyword(), (Session.t() -> result)) ::
          result | {:error, Error.t()}
        when result: term()
  def with_session(target, opts, fun) when is_function(fun, 1) do
    case classify_target!(target) do
      {:ephemeral, device_or_udid} ->
        opts = Options.validate!(opts, :ephemeral)
        deadline = Deadline.new(Keyword.get(opts, :timeout, @default_timeout))
        run_ephemeral_session(device_or_udid, opts, deadline, fun)

      {_kind, _value} ->
        raise ArgumentError, "invalid target"
    end
  end

  # ---------------------------------------------------------------------------
  # Raw TCP port forwarding & lockdownd services
  # ---------------------------------------------------------------------------

  @doc """
  Opens a raw TCP tunnel to `port` on `target` (`%Cordial.Device{}` or `udid`)
  via `usbmuxd` `Connect`, returning a passive-mode `%Cordial.Channel{}`.
  """
  @spec connect(Device.t() | String.t(), :inet.port_number(), keyword()) ::
          {:ok, Channel.t()} | {:error, Error.t()}
  def connect(target, port, opts \\ []) do
    Usbmux.connect(target, port, opts)
  end

  @doc """
  Opens any named `lockdownd` service on `target` (`%Cordial.Device{}`, `udid`,
  or a `Cordial.Session`):

  1. Calls `StartService` on `lockdownd` to obtain `%{port, ssl?}`.
  2. Connects a new `usbmuxd` TCP tunnel to `port`.
  3. Upgrades the channel to TLS when `ssl?` is `true`.

  Returns a passive-mode `%Cordial.Channel{}` owned by the calling process.

  A session handles negotiation, supplies the tunnel route and stays open.
  Call from the process using the session. Conflicting endpoint or transport
  options raise before `StartService`. An unauthenticated
  `Cordial.Lockdown.Conn` returns a `:not_authenticated` error.
  """
  @spec open_service(target(), String.t(), keyword()) ::
          {:ok, Channel.t()} | {:error, Error.t()}
  def open_service(target, service_name, opts \\ [])

  def open_service(target, service_name, opts)
      when is_binary(service_name) and byte_size(service_name) > 0 do
    case classify_target!(target) do
      {:ephemeral, device_or_udid} ->
        opts = Options.validate!(opts, :ephemeral)
        deadline = Deadline.new(Keyword.get(opts, :timeout, @default_timeout))

        run_ephemeral_session(device_or_udid, opts, deadline, fn session ->
          do_open_service(session, service_name, opts, deadline)
        end)

      {:session, session} ->
        opts = Options.validate!(opts, :service)
        deadline = Deadline.new(Keyword.get(opts, :timeout, @default_timeout))
        do_open_service(session, service_name, opts, deadline)

      {:conn, _conn} ->
        Options.validate!(opts, :service)
        {:error, Error.new(:not_authenticated)}
    end
  end

  @doc """
  Opens a service with `open_service/3`, runs `fun.(channel)` in the calling
  process and closes the channel when the callback finishes. A
  `Cordial.Session` target stays open.

  Returns the callback result unchanged. Raises, throws and exits propagate
  after cleanup. If setup fails, the callback is skipped and the error
  propagates as it would from `open_service/3`.

  The same options as `open_service/3` apply. The `:timeout` budget covers
  setup only. Set timeouts separately for operations inside the callback.
  Use `open_service/3` directly to keep a channel beyond the callback.

      Cordial.with_service(device, "com.example.service", [timeout: 5_000], fn channel ->
        Cordial.Channel.request_plist(channel, %{"Request" => "Info"}, 1_000)
      end)
  """
  @spec with_service(target(), String.t(), (Channel.t() -> result)) ::
          result | {:error, Error.t()}
        when result: term()
  @spec with_service(target(), String.t(), keyword(), (Channel.t() -> result)) ::
          result | {:error, Error.t()}
        when result: term()
  def with_service(target, service_name, opts \\ [], fun) when is_function(fun, 1) do
    with {:ok, channel} <- open_service(target, service_name, opts) do
      try do
        fun.(channel)
      after
        Channel.close(channel)
      end
    end
  end

  # ---------------------------------------------------------------------------
  # Internal helpers
  # ---------------------------------------------------------------------------

  defp run_ephemeral_session(device_or_udid, opts, deadline, fun) do
    connect_opts =
      opts
      |> Options.take(:connect)
      |> Keyword.put(:timeout, Deadline.remaining(deadline))

    with {:ok, conn} <- Lockdown.connect(device_or_udid, connect_opts),
         {:ok, session} <- start_owned_session(conn, opts, deadline) do
      try do
        fun.(session)
      after
        stop_ephemeral_session(session, deadline)
      end
    end
  end

  # A rejected StartSession leaves the connection open for another attempt.
  # Nobody else holds this one, so close it on any failure.
  defp start_owned_session(conn, opts, deadline) do
    session_opts =
      opts
      |> Keyword.take([:pair_record, :host_id, :system_buid])
      |> Keyword.put(:timeout, Deadline.remaining(deadline))

    Lockdown.start_session(conn, session_opts)
  catch
    kind, reason ->
      Lockdown.close(conn, Deadline.remaining(deadline))
      :erlang.raise(kind, reason, __STACKTRACE__)
  else
    {:ok, _session} = success ->
      success

    error ->
      Lockdown.close(conn, Deadline.remaining(deadline))
      error
  end

  # Best effort: teardown must not mask the callback's result or exception.
  # StopSession closes the socket whatever its outcome.
  defp stop_ephemeral_session(session, deadline) do
    case cleanup_timeout(deadline) do
      0 -> Lockdown.close(session, 0)
      timeout -> Lockdown.stop_session(session, timeout: timeout)
    end

    :ok
  catch
    _kind, _reason -> Lockdown.close(session, Deadline.remaining(deadline))
  end

  defp cleanup_timeout(:infinity), do: @cleanup_timeout
  defp cleanup_timeout(deadline), do: min(Deadline.remaining(deadline), @cleanup_timeout)

  defp do_open_service(session, service_name, opts, deadline) do
    {:ok, %{link: link, pair_record: session_record}} = Session.fetch(session)
    Usbmux.validate_route!(link, opts)

    with {:ok, %{port: port, ssl?: ssl?}} <-
           Lockdown.start_service(session, service_name, timeout: Deadline.remaining(deadline)),
         connect_opts = [
           endpoint: link.endpoint,
           transport: link.transport,
           timeout: Deadline.remaining(deadline)
         ],
         {:ok, channel} <- Usbmux.connect(link.device, port, connect_opts) do
      if ssl? do
        pair_record = Keyword.get(opts, :pair_record) || session_record
        upgrade_service_channel(channel, pair_record, deadline)
      else
        {:ok, channel}
      end
    end
  end

  defp upgrade_service_channel(channel, pair_record, deadline) do
    Channel.close_on_error(channel, fn ->
      Usbmux.upgrade_tls(channel, pair_record, Deadline.remaining(deadline))
    end)
  end

  defp classify_target!(%Device{id: id} = device) when is_integer(id) and id >= 0,
    do: {:ephemeral, device}

  defp classify_target!(udid) when is_binary(udid), do: {:ephemeral, udid}

  defp classify_target!(target) do
    cond do
      match?({:ok, _}, Session.fetch(target)) -> {:session, target}
      match?({:ok, _}, Lockdown.Conn.fetch(target)) -> {:conn, target}
      true -> raise ArgumentError, "invalid target"
    end
  end
end
