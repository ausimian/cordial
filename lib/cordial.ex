defmodule Cordial do
  @moduledoc """
  Elixir library for controlling iOS devices via `usbmuxd` and `lockdownd`,
  backed by ExUnit tests and Lean 4 formal proofs via Lynx.

  Provides stateless `usbmuxd` discovery (`devices/1`, `device/2`,
  `read_buid/1`, `read_pair_record/2`), scoped authenticated `lockdownd`
  sessions (`with_session/3`), raw TCP port forwarding (`connect/3`), and
  generic `lockdownd` service opening (`open_service/3`).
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

  alias Cordial.{Channel, Device, Error, Lockdown, Usbmux}

  @default_timeout 5_000
  @cleanup_timeout 2_000

  @typedoc """
  Polymorphic device target accepted by high-level Cordial operations:

    * `%Cordial.Device{}` — avoids an extra `ListDevices` round-trip.
    * `udid :: String.t()` — resolved via `usbmuxd`.
    * `conn :: GenServer.server()` — an already-open `Cordial.Lockdown` session.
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
    * `:transport` — optional `Cordial.Transport` module (default `Cordial.Transport.Socket`).
  """
  @spec devices(keyword()) :: {:ok, [Device.t()]} | {:error, Error.t()}
  def devices(opts \\ []) when is_list(opts) do
    Usbmux.list_devices(opts)
  end

  @doc """
  Looks up a single attached device by `udid` via `usbmuxd`.

  When a device is attached over both USB and Wi-Fi/network, USB is preferred.
  Returns `{:error, %Cordial.Error{reason: :device_not_found}}` if no matching
  device is attached.
  """
  @spec device(String.t(), keyword()) :: {:ok, Device.t()} | {:error, Error.t()}
  def device(udid, opts \\ []) when is_list(opts) do
    Usbmux.device(udid, opts)
  end

  @doc """
  Reads the host `SystemBUID` from `usbmuxd` (`ReadBUID`).
  """
  @spec read_buid(keyword()) :: {:ok, String.t()} | {:error, Error.t()}
  def read_buid(opts \\ []) when is_list(opts) do
    Usbmux.read_buid(opts)
  end

  @doc """
  Reads and decodes the stored `usbmuxd` pair record plist for `udid`
  (`ReadPairRecord`).

  Returns `{:error, %Cordial.Error{reason: :pair_record_not_found, detail: udid}}`
  when no pair record exists for `udid`.
  """
  @spec read_pair_record(String.t(), keyword()) :: {:ok, map()} | {:error, Error.t()}
  def read_pair_record(udid, opts \\ []) when is_list(opts) do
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
  return or exception.

  When `target` is an already-open `Cordial.Lockdown` server (`GenServer.server()`),
  verifies that its underlying `lockdownd` session is active (`:session_active`)
  before invoking `fun.(conn)` and reuses it directly without stopping or closing it.
  """
  @spec with_session(target(), (GenServer.server() -> result)) ::
          result | {:error, Error.t()}
        when result: term()
  def with_session(target, fun) when is_function(fun, 1) do
    with_session(target, [], fun)
  end

  @spec with_session(target(), keyword(), (GenServer.server() -> result)) ::
          result | {:error, Error.t()}
        when result: term()
  def with_session(target, opts, fun) when is_list(opts) and is_function(fun, 1) do
    with {:ok, timeout} <- extract_timeout(opts) do
      do_with_session(target, opts, Usbmux.make_deadline(timeout), fun)
    end
  end

  def with_session(_target, opts, _fun) when not is_list(opts) do
    {:error, Error.new(:invalid_option, opts)}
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
  def connect(target, port, opts \\ []) when is_list(opts) do
    Usbmux.connect(target, port, opts)
  end

  @doc """
  Opens any named `lockdownd` service on `target` (`%Cordial.Device{}`, `udid`,
  or an active `Cordial.Lockdown` session):

  1. Calls `StartService` on `lockdownd` to obtain `%{port, ssl?}`.
  2. Connects a new `usbmuxd` TCP tunnel to `port`.
  3. Upgrades the channel to TLS when `ssl?` is `true`.

  Returns a passive-mode `%Cordial.Channel{}` owned by the calling process.

  When reusing an existing `Cordial.Lockdown` session running on another BEAM
  node, the session's `usbmuxd` endpoint must identify the same daemon from both
  nodes; node-local endpoints (such as `{:local, path}` Unix sockets or loopback
  TCP addresses) are rejected with `{:error, %Cordial.Error{reason: :invalid_target}}`
  before `StartService` is issued.
  """
  @spec open_service(target(), String.t(), keyword()) ::
          {:ok, Channel.t()} | {:error, Error.t()}
  def open_service(target, service_name, opts \\ [])

  def open_service(target, service_name, opts)
      when is_binary(service_name) and byte_size(service_name) > 0 and is_list(opts) do
    with {:ok, timeout} <- extract_timeout(opts),
         {:ok, target_kind} <- classify_target(target) do
      open_service_for_target(target_kind, service_name, opts, Usbmux.make_deadline(timeout))
    end
  end

  def open_service(_target, service_name, opts) when is_list(opts) do
    {:error, Error.new(:invalid_argument, {:service_name, service_name})}
  end

  def open_service(_target, _service_name, opts) do
    {:error, Error.new(:invalid_option, opts)}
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

  defp do_with_session(target, opts, deadline, fun) do
    with {:ok, target_kind} <- classify_target(target) do
      run_with_session(target_kind, opts, deadline, fun)
    end
  end

  defp run_with_session({:ephemeral, device_or_udid}, opts, deadline, fun) do
    run_ephemeral_session(device_or_udid, opts, deadline, fun)
  end

  defp run_with_session({:server, server}, _opts, deadline, fun) do
    with :ok <- ensure_active_session(server, deadline) do
      fun.(server)
    end
  end

  defp ensure_active_session(server, deadline) do
    case Lockdown.phase(server, timeout: Usbmux.remaining_timeout(deadline)) do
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
      |> Keyword.put(:timeout, Usbmux.remaining_timeout(deadline))
      |> Keyword.put(:owner, self())

    with {:ok, conn} <- Lockdown.open(device_or_udid, open_opts) do
      session_opts = Keyword.put(opts, :timeout, Usbmux.remaining_timeout(deadline))

      case Lockdown.start_session(conn, session_opts) do
        :ok ->
          try do
            fun.(conn)
          after
            teardown_ephemeral_session(conn, deadline)
          end

        {:error, err} ->
          stop_ephemeral_conn(conn, deadline)
          {:error, err}
      end
    end
  end

  defp teardown_ephemeral_session(conn, deadline) do
    case cleanup_timeout(deadline) do
      0 ->
        :ok

      timeout ->
        _ = Lockdown.stop_session(conn, timeout: timeout)
    end

    stop_ephemeral_conn(conn, deadline)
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
        end
    end
  end

  defp stop_ephemeral_conn_async(conn) do
    spawn(fn ->
      try do
        :ok = Lockdown.stop(conn, @cleanup_timeout)
      catch
        :exit, :timeout -> kill_ephemeral_conn(conn)
        :exit, {:timeout, _} -> kill_ephemeral_conn(conn)
        :error, :timeout_value -> kill_ephemeral_conn(conn)
      end
    end)

    :ok
  end

  defp kill_ephemeral_conn(conn) when is_pid(conn) do
    if Process.alive?(conn) do
      Process.exit(conn, :kill)
    end

    :ok
  end

  defp cleanup_timeout(:infinity), do: @cleanup_timeout
  defp cleanup_timeout(deadline), do: min(Usbmux.remaining_timeout(deadline), @cleanup_timeout)

  defp do_open_service(conn, service_name, opts, deadline) do
    with {:ok, ctx} <- Lockdown.context(conn, Usbmux.remaining_timeout(deadline)),
         :ok <- validate_session_endpoint(opts, ctx),
         {:ok, %{port: port, ssl?: ssl?}} <-
           Lockdown.start_service(conn, service_name, timeout: Usbmux.remaining_timeout(deadline)),
         connect_opts = [
           endpoint: ctx.endpoint,
           transport: ctx.transport,
           timeout: Usbmux.remaining_timeout(deadline)
         ],
         {:ok, channel} <- Usbmux.connect(ctx.device, port, connect_opts) do
      if ssl? do
        upgrade_service_channel(channel, ctx, opts, ctx.endpoint, deadline)
      else
        {:ok, channel}
      end
    end
  end

  defp validate_session_endpoint(opts, ctx) do
    with :ok <- check_endpoint_override(opts, ctx.endpoint) do
      check_remote_session_endpoint(ctx)
    end
  end

  defp check_endpoint_override(opts, session_endpoint) do
    case Keyword.fetch(opts, :endpoint) do
      {:ok, ^session_endpoint} -> :ok
      {:ok, conflicting} -> {:error, Error.new(:invalid_option, {:endpoint, conflicting})}
      :error -> :ok
    end
  end

  defp check_remote_session_endpoint(%{conn: conn_pid, endpoint: endpoint})
       when is_pid(conn_pid) do
    if node(conn_pid) != node() and node_local_endpoint?(endpoint) do
      {:error, Error.new(:invalid_target, {:remote_local_endpoint, node(conn_pid), endpoint})}
    else
      :ok
    end
  end

  defp node_local_endpoint?({:local, _path}), do: true
  defp node_local_endpoint?({:tcp, host, _port}), do: loopback_host?(host)
  defp node_local_endpoint?(_endpoint), do: false

  defp loopback_host?({127, _, _, _}), do: true
  defp loopback_host?({0, 0, 0, 0}), do: true
  defp loopback_host?({0, 0, 0, 0, 0, 0, 0, 1}), do: true
  defp loopback_host?({0, 0, 0, 0, 0, 0, 0, 0}), do: true
  defp loopback_host?({0, 0, 0, 0, 0, 0xFFFF, hi, _lo}) when hi in 0x7F00..0x7FFF, do: true
  defp loopback_host?({0, 0, 0, 0, 0, 0xFFFF, 0, 0}), do: true

  defp loopback_host?(host) when is_binary(host) do
    if String.valid?(host) and :binary.match(host, <<0>>) == :nomatch do
      case :inet.parse_address(String.to_charlist(host)) do
        {:ok, ip} -> loopback_host?(ip)
        {:error, :einval} -> loopback_hostname?(host)
      end
    else
      false
    end
  end

  defp loopback_host?(host) when is_list(host) do
    if valid_host_charlist?(host) do
      case :inet.parse_address(host) do
        {:ok, ip} -> loopback_host?(ip)
        {:error, :einval} -> host |> List.to_string() |> loopback_hostname?()
      end
    else
      false
    end
  end

  defp loopback_host?(_host), do: false

  defp loopback_hostname?(hostname) do
    normalized =
      hostname
      |> String.downcase()
      |> String.replace_suffix(".", "")

    normalized == "localhost" or String.ends_with?(normalized, ".localhost")
  end

  defp valid_host_charlist?([]), do: true

  defp valid_host_charlist?([ch | rest]) when is_integer(ch) and ch >= 1 and ch <= 255 do
    valid_host_charlist?(rest)
  end

  defp valid_host_charlist?(_other), do: false

  defp upgrade_service_channel(channel, ctx, opts, endpoint, deadline) do
    with {:ok, pair_record} <- resolve_service_pair_record(ctx, opts, endpoint, deadline),
         {:ok, tls_channel} <-
           Usbmux.upgrade_tls(channel, pair_record, Usbmux.remaining_timeout(deadline)) do
      {:ok, tls_channel}
    else
      {:error, err} ->
        :ok = Channel.close(channel)
        {:error, err}
    end
  end

  defp resolve_service_pair_record(ctx, opts, endpoint, deadline) do
    case Keyword.fetch(opts, :pair_record) do
      {:ok, pr} when pr != nil ->
        {:ok, pr}

      _ ->
        if ctx.pair_record != nil do
          {:ok, ctx.pair_record}
        else
          Usbmux.read_pair_record(
            ctx.device.udid,
            endpoint: endpoint,
            transport: ctx.transport,
            timeout: Usbmux.remaining_timeout(deadline)
          )
        end
    end
  end

  defp classify_target(%Device{id: id} = device) when is_integer(id) and id >= 0 do
    {:ok, {:ephemeral, device}}
  end

  defp classify_target(udid) when is_binary(udid) do
    {:ok, {:ephemeral, udid}}
  end

  defp classify_target(pid) when is_pid(pid) do
    {:ok, {:server, pid}}
  end

  defp classify_target(name) when is_atom(name) and not is_nil(name) and not is_boolean(name) do
    {:ok, {:server, name}}
  end

  defp classify_target({:global, _term} = server) do
    {:ok, {:server, server}}
  end

  defp classify_target({:via, mod, _term} = server) when is_atom(mod) do
    {:ok, {:server, server}}
  end

  defp classify_target({name, node} = server) when is_atom(name) and is_atom(node) do
    {:ok, {:server, server}}
  end

  defp classify_target(invalid) do
    {:error, Error.new(:invalid_target, invalid)}
  end

  defp extract_timeout(opts) do
    if Keyword.keyword?(opts) do
      Usbmux.validate_timeout(Keyword.get(opts, :timeout, @default_timeout))
    else
      {:error, Error.new(:invalid_option, opts)}
    end
  end
end
