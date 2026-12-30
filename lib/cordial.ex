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
  accept the options of `Cordial.Lockdown.open/2` except `:owner` (the caller owns
  the temporary connection), plus `:host_id` and `:system_buid`.

  For a borrowed session, pass only `:timeout` and matching `:endpoint`
  or `:transport` values. The worker supplies the route, so matching it
  requires a context lookup. Service calls also accept `:pair_record`
  for TLS on the new channel. Setup options for an existing worker raise.
  Syslog's own worker options still apply when borrowing a session.

  ## Resource ownership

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
      Cordial.Transport.Socket,
      Cordial.Codec,
      Cordial.Server
    ],
    exports: :all

  alias Cordial.{Channel, Deadline, Device, Error, Lockdown, Options, Usbmux, Worker}

  @default_timeout 5_000
  @cleanup_timeout 2_000

  @typedoc """
  Polymorphic device target accepted by high-level Cordial operations:

    * `%Cordial.Device{}` — reuses the originating endpoint and transport
      without another `ListDevices` round-trip. Conflicting options raise.
    * `udid :: String.t()` — resolved via `usbmuxd`.
    * `conn :: GenServer.server()` — a local `Cordial.Lockdown` session.
  """
  @type target :: Device.t() | String.t() | GenServer.server()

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
  Runs `fun.(conn)` with an authenticated `Cordial.Lockdown` session.

  When `target` is a `%Cordial.Device{}` or `udid`, opens an ephemeral
  `Cordial.Lockdown` connection, starts a TLS session via `StartSession`,
  invokes `fun.(conn)`, and performs best-effort `StopSession` (bounded by the
  remaining `:timeout` budget, capped at 2 seconds) plus connection teardown on
  return or exception. If setup fails, the connection is still released.
  Automatic pair record lookup returns an `:invalid_udid` error when the
  device has no usable UDID. Supply `:pair_record` to use an ID-only device.

  When `target` is an already-open `Cordial.Lockdown` server (`GenServer.server()`),
  verifies that its underlying `lockdownd` session is active (`:session_active`)
  and passes its resolved local PID to `fun` without stopping or closing it.
  """
  @spec with_session(target(), (pid() -> result)) ::
          result | {:error, Error.t()}
        when result: term()
  def with_session(target, fun) when is_function(fun, 1) do
    with_session(target, [], fun)
  end

  @spec with_session(target(), keyword(), (pid() -> result)) ::
          result | {:error, Error.t()}
        when result: term()
  def with_session(target, opts, fun) when is_function(fun, 1) do
    target = classify_target!(target)
    opts = session_opts!(target, opts, :borrowed_session)
    deadline = Deadline.new(Keyword.get(opts, :timeout, @default_timeout))
    run_with_session(target, opts, deadline, fun)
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
  or an active `Cordial.Lockdown` session):

  1. Calls `StartService` on `lockdownd` to obtain `%{port, ssl?}`.
  2. Connects a new `usbmuxd` TCP tunnel to `port`.
  3. Upgrades the channel to TLS when `ssl?` is `true`.

  Returns a passive-mode `%Cordial.Channel{}` owned by the calling process.

  A borrowed session must be local. The same PID handles negotiation and
  supplies the tunnel route. Conflicting endpoint or transport options raise
  before `StartService`.
  """
  @spec open_service(target(), String.t(), keyword()) ::
          {:ok, Channel.t()} | {:error, Error.t()}
  def open_service(target, service_name, opts \\ [])

  def open_service(target, service_name, opts)
      when is_binary(service_name) and byte_size(service_name) > 0 do
    target = classify_target!(target)
    opts = session_opts!(target, opts, :borrowed_service)
    deadline = Deadline.new(Keyword.get(opts, :timeout, @default_timeout))
    open_service_for_target(target, service_name, opts, deadline)
  end

  @doc """
  Opens a service with `open_service/3`, runs `fun.(channel)` in the calling
  process and closes the channel when the callback finishes. A borrowed
  Lockdown session stays open.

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

  defp open_service_for_target({:ephemeral, device_or_udid}, service_name, opts, deadline) do
    run_ephemeral_session(device_or_udid, opts, deadline, fn conn ->
      do_open_service(conn, service_name, opts, deadline)
    end)
  end

  defp open_service_for_target({:server, server}, service_name, opts, deadline) do
    do_open_service(server, service_name, opts, deadline)
  end

  defp run_with_session({:ephemeral, device_or_udid}, opts, deadline, fun) do
    run_ephemeral_session(device_or_udid, opts, deadline, fun)
  end

  defp run_with_session({:server, server}, opts, deadline, fun) do
    with {:ok, ctx} <- Lockdown.context(server, Deadline.remaining(deadline)),
         :ok <- Usbmux.validate_route!(ctx, opts),
         :ok <- ensure_active_session(ctx.conn, deadline) do
      fun.(ctx.conn)
    end
  end

  defp ensure_active_session(server, deadline) do
    case Lockdown.phase(server, timeout: Deadline.remaining(deadline)) do
      {:ok, :session_active} -> :ok
      {:ok, :closed} -> {:error, Error.new(:closed)}
      {:ok, :connected} -> {:error, Error.new(:not_authenticated)}
      {:ok, phase} -> {:error, Error.new(:invalid_state, phase)}
      {:error, %Error{} = err} -> {:error, err}
    end
  end

  defp run_ephemeral_session(device_or_udid, opts, deadline, fun) do
    open_opts =
      opts
      |> Options.take(:open)
      |> Keyword.put(:timeout, Deadline.remaining(deadline))
      |> Keyword.put(:owner, self())

    with {:ok, conn} <- Lockdown.open(device_or_udid, open_opts) do
      try do
        session_opts =
          opts
          |> Options.take(:start_session)
          |> Keyword.put(:timeout, Deadline.remaining(deadline))

        with :ok <- Lockdown.start_session(conn, session_opts) do
          run_authenticated_session(conn, deadline, fun)
        end
      after
        stop_ephemeral_conn(conn, deadline)
      end
    end
  end

  defp run_authenticated_session(conn, deadline, fun) do
    fun.(conn)
  after
    stop_ephemeral_session(conn, deadline)
  end

  defp stop_ephemeral_session(conn, deadline) do
    case cleanup_timeout(deadline) do
      0 -> :ok
      timeout -> Lockdown.stop_session(conn, timeout: timeout)
    end
  catch
    # A worker crash during best-effort teardown must not mask the callback.
    :exit, _ -> :ok
  end

  defp stop_ephemeral_conn(conn, deadline) do
    case cleanup_timeout(deadline) do
      0 ->
        stop_ephemeral_conn_async(conn)

      timeout ->
        try do
          :ok = Lockdown.stop(conn, timeout)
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
        :ok = Lockdown.stop(conn, @cleanup_timeout)
      catch
        :exit, :timeout -> Worker.kill(conn)
        :exit, {:timeout, _} -> Worker.kill(conn)
        :error, :timeout_value -> Worker.kill(conn)
      end
    end)

    :ok
  end

  defp cleanup_timeout(:infinity), do: @cleanup_timeout
  defp cleanup_timeout(deadline), do: min(Deadline.remaining(deadline), @cleanup_timeout)

  defp do_open_service(conn, service_name, opts, deadline) do
    with {:ok, ctx} <- Lockdown.context(conn, Deadline.remaining(deadline)),
         :ok <- Usbmux.validate_route!(ctx, opts),
         {:ok, %{port: port, ssl?: ssl?}} <-
           Lockdown.start_service(ctx.conn, service_name, timeout: Deadline.remaining(deadline)),
         {:ok, pair_record} <- service_credentials(ssl?, ctx, opts, deadline),
         connect_opts = [
           endpoint: ctx.endpoint,
           transport: ctx.transport,
           timeout: Deadline.remaining(deadline)
         ],
         {:ok, channel} <- Usbmux.connect(ctx.device, port, connect_opts) do
      if ssl? do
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

  defp service_credentials(false, _, _, _), do: {:ok, nil}

  defp service_credentials(true, ctx, opts, deadline),
    do: Lockdown.resolve_pair_record(ctx, opts, deadline)

  defp classify_target!(%Device{id: id} = device) when is_integer(id) and id >= 0,
    do: {:ephemeral, device}

  defp classify_target!(udid) when is_binary(udid), do: {:ephemeral, udid}
  defp classify_target!(pid) when is_pid(pid), do: {:server, pid}

  defp classify_target!(name) when is_atom(name) and not is_nil(name) and not is_boolean(name),
    do: {:server, name}

  defp classify_target!({:global, _term} = server), do: {:server, server}
  defp classify_target!({:via, mod, _term} = server) when is_atom(mod), do: {:server, server}

  defp classify_target!({name, node} = server) when is_atom(name) and is_atom(node),
    do: {:server, server}

  defp classify_target!(_invalid), do: raise(ArgumentError, "invalid target")

  defp session_opts!({:ephemeral, _}, opts, _), do: Options.validate!(opts, :ephemeral)
  defp session_opts!({:server, _}, opts, operation), do: Options.validate!(opts, operation)
end
