defmodule Cordial.Monitor do
  @moduledoc """
  Opt-in hotplug monitor wrapping `Cordial.Server.Monitor` (one-shot by
  default) or `Cordial.Monitor.Supervisor` (when `:reconnect` is enabled).

  Maintains a persistent `usbmuxd` `Listen` stream and broadcasts device
  attach/detach and stream lifecycle events to subscribed processes:

      {tag, {:attached, %Cordial.Device{}}}
      {tag, {:detached, %Cordial.Device{}}}
      {tag, :closed}
      {tag, {:error, %Cordial.Error{}}}

  When `:reconnect` is enabled, two additional non-terminal lifecycle events
  report temporary daemon outages and restoration without dropping
  subscriptions:

      {tag, {:disconnected, %Cordial.Error{}}}
      {tag, :reconnected}

  ## Startup Modes

  ### Opt-in Application Configuration (`config :cordial, :monitor`)

  `:cordial` starts no monitor by default (`config :cordial, :monitor, false`)
  so importing the library performs no background I/O. Set
  `config :cordial, :monitor, true` (or a keyword list of monitor options) to
  start a reconnecting monitor registered as `Cordial.Monitor` under
  `Cordial.Supervisor` with `reconnect: [retry_initial?: true]` by default:

      config :cordial, :monitor, true

      # Then call the convenience arities targeting Cordial.Monitor:
      {:ok, devices} = Cordial.Monitor.devices()
      {:ok, devices} = Cordial.Monitor.subscribe(tag)
      :ok = Cordial.Monitor.unsubscribe(tag)

  ### Caller-Supervised Tree (`child_spec/1`)

  Add `Cordial.Monitor` to your own supervision tree when you want explicit
  control over its lifetime, name, or shutdown ordering:

      children = [
        # One-shot (default, reconnect: false):
        {Cordial.Monitor, name: MyApp.DeviceMonitor},

        # Reconnecting (supervises Server.Monitor + Coordinator):
        {Cordial.Monitor, name: MyApp.ReconnectingMonitor, reconnect: true}
      ]

  ### One-Shot Semantics (`reconnect: false`, default)

  During startup, `Cordial.Monitor` connects to `usbmuxd`, sends `Listen`, and
  waits for the initial `Listen` `Result` acknowledgement (bounded by
  `:timeout`, default `5_000` ms) before reporting `{:ok, pid}`. If `usbmuxd`
  rejects `Listen`, closes the stream, sends a malformed response, or does not
  respond in time, `init/1` stops with `%Cordial.Error{}` (preserving
  `:usbmux_error` and its detail).

  When the underlying `usbmuxd` stream closes or fails after startup,
  `Cordial.Monitor` delivers a single terminal notification to every current
  subscriber and demonitors them.

  When started via `child_spec/1` under a supervision tree, `:stop_on_close?`
  and `:trap_exit?` default to `true` and `restart: :transient` is used.
  Terminal `usbmuxd` closures stop the worker with
  `{:shutdown, %Cordial.Error{}}` without exhausting the supervisor's restart
  budget, orderly supervisor shutdown runs `terminate/2` to notify active
  subscribers with `{tag, :closed}`, and unexpected crashes are restarted
  automatically.

  Direct `start_link/1` calls default `:stop_on_close?` and `:trap_exit?` to
  `false` and support only one-shot (`reconnect: false`) mode.

  ### Reconnecting Semantics (`reconnect: true | keyword()`)

  When `:reconnect` is enabled via `child_spec/1`, `config :cordial, :monitor`,
  or `Cordial.Monitor.Supervisor`, a `Cordial.Monitor.Supervisor` (`:rest_for_one`)
  supervises an internal worker `DynamicSupervisor` (holding the 0-or-1
  `:temporary` `Cordial.Server.Monitor`) followed by an internal coordinator
  (`restart: :transient`, registered under `:name`, defaulting to
  `Cordial.Monitor`).

  - **Retryable outages** (`:closed`, `:transport_error`, `:timeout`):
    - On `:listening -> :reconnecting`, the coordinator broadcasts
      `{tag, {:disconnected, %Cordial.Error{}}}` once to every subscriber and
      clears its device registry (no synthetic `:detached` events).
    - While `:reconnecting`, `devices/1,2` returns
      `{:error, %Cordial.Error{reason: :disconnected, detail: last_error}}`
      (with `detail: nil` before the first failed attempt under
      `retry_initial?: true` or immediately after a coordinator restart), so
      stale attachments are never exposed. `subscribe/2,3` returns `{:ok, []}`
      and immediately delivers `{tag, {:disconnected, err}}` for new
      `{pid, tag}` subscriptions (where `err` is `last_error`, or
      `%Cordial.Error{reason: :disconnected}` before any failed attempt).
      `unsubscribe/2,3` and subscriber `:DOWN` are processed immediately.
    - Consecutive failed retries advance capped exponential backoff with
      downward proportional jitter without spamming `:disconnected`.
    - Once a fresh `Listen` `Result: 0` succeeds, backoff resets, the
      coordinator emits `{tag, :reconnected}` followed immediately by
      `{tag, {:attached, %Cordial.Device{}}}` for each coalesced device
      (sorted by `id`) and all subsequent `Attached`/`Detached` frames.
      Subscribers should reset their cached view on `:disconnected` (or
      `:reconnected`) and rebuild from subsequent `:attached` / `:detached`
      events rather than assuming `Listen` `Result: 0` marks end-of-snapshot.
  - **Terminal failures, shutdown, and recovery**:
    - Deliberate `stop/1,2` or supervisor shutdown delivers `{tag, :closed}`
      once and demonitors subscribers.
    - Exhausting finite `:max_attempts` logs an error and delivers
      `{tag, {:error, %Cordial.Error{reason: :reconnect_exhausted, detail: last_error}}}`
      once and demonitors subscribers.
    - Non-retryable errors (`:usbmux_error`, `:invalid_frame`,
      `:invalid_option`, `:invalid_state`) log an error and fail immediately
      with `{tag, {:error, err}}` once and demonitor subscribers.
    - `:stop_on_close?` is ignored on retryable outages and honored on
      terminal failures (`true` exits `{:shutdown, err}` cleanly under
      `restart: :transient`; `false` keeps the coordinator alive in `:closed`).
    - After deliberate `stop/1,2` or a terminal failure with
      `stop_on_close?: true`, `Cordial.Monitor.Supervisor` remains alive with
      the `:transient` coordinator stopped. Recover by restarting the monitor
      child under its parent supervisor with `Supervisor.terminate_child/2`
      followed by `Supervisor.restart_child/2` using the child ID (`:name`,
      defaulting to `Cordial.Monitor`). If the internal worker supervisor
      crashes, `:rest_for_one` shuts down the coordinator cleanly (delivering
      `{tag, :closed}` to active subscribers) before restarting both children
      and reconnecting; if the coordinator itself is brutally killed,
      `Cordial.Monitor.Supervisor` restarts it automatically, and existing
      subscribers lose their subscriptions (use `Process.monitor/1` on the
      registered name to detect unexpected crashes).
  """

  alias Cordial.Codec.Mux, as: MuxCodec
  alias Cordial.{Device, Error, Options, Worker}
  alias Cordial.Monitor.Supervisor, as: MonitorSupervisor
  alias Cordial.Server.Monitor, as: ServerMonitor
  alias Cordial.Transport.Socket

  @default_timeout 5_000

  @doc """
  Returns a supervisor child specification for `Cordial.Monitor`.

  When `:reconnect` is `false` (default), returns a one-shot
  `Cordial.Server.Monitor` child specification with `stop_on_close?: true`,
  `trap_exit?: true`, and `restart: :transient`.

  When `:reconnect` is `true` or a keyword list, delegates to
  `Cordial.Monitor.Supervisor.child_spec/1`, defaulting `name: Cordial.Monitor`,
  `stop_on_close?: true`, and `trap_exit?: true`.
  """
  @spec child_spec(keyword()) :: Supervisor.child_spec()
  def child_spec(opts) do
    opts = monitor_opts!(opts)

    if reconnect_enabled?(opts) do
      opts
      |> Keyword.put_new(:name, __MODULE__)
      |> Keyword.put_new(:stop_on_close?, true)
      |> Keyword.put_new(:trap_exit?, true)
      |> MonitorSupervisor.child_spec()
    else
      start_opts =
        opts
        |> Keyword.put_new(:stop_on_close?, true)
        |> Keyword.put_new(:trap_exit?, true)

      %{
        id: Keyword.get(opts, :name, __MODULE__),
        start: {__MODULE__, :start_link, [start_opts]},
        restart: :transient
      }
    end
  end

  @doc """
  Starts a one-shot `Cordial.Monitor` process linked to the caller.

  Connects to `usbmuxd`, sends `Listen`, and waits for the initial `Listen`
  `Result` acknowledgement (bounded by `:timeout`, default `5_000` ms) before
  returning `{:ok, pid}`. If `usbmuxd` rejects `Listen`, closes early, sends a
  malformed response, or times out, `init/1` stops with `%Cordial.Error{}`
  (returning `{:error, %Cordial.Error{}}` to supervisors and exit-trapping
  callers, or exiting a non-trapping linked caller with `%Cordial.Error{}`; if
  a custom transport ignores its timeout and OTP's `start_link/3` timer fires,
  `{:error, %Cordial.Error{reason: :timeout}}` is returned directly).

  Passing `:reconnect` enabled (`true` or a keyword list) raises
  `ArgumentError`. Use `config :cordial, :monitor`, supervise
  `{Cordial.Monitor, opts}`, or start `Cordial.Monitor.Supervisor` directly
  for reconnecting monitors.

  ## Options

    * `:endpoint` — `usbmuxd` endpoint (default `{:local, "/var/run/usbmuxd"}`).
    * `:timeout` — startup budget in milliseconds or `:infinity` for connecting
      and awaiting the initial `Listen` `Result` (default `5_000`).
    * `:name` — optional `GenServer` registration name.
    * `:max_frame_size` — optional maximum `usbmuxd` frame size in bytes.
    * `:reconnect` — `false` (default), `true`, or keyword list (only
      supported via `child_spec/1`, `config :cordial, :monitor`, or
      `Cordial.Monitor.Supervisor`):
      * `:initial_delay` — positive integer milliseconds (`1..4_294_967_295`)
        before first retry (default `200`).
      * `:max_delay` — positive integer milliseconds ceiling
        (`initial_delay..4_294_967_295`, default `10_000`).
      * `:jitter` — number in `0.0..1.0` specifying downward proportional
        jitter (default `0.25`).
      * `:max_attempts` — positive integer or `:infinity` consecutive retry
        attempts before `:reconnect_exhausted` (default `:infinity`).
      * `:retry_initial?` — boolean controlling whether initial connection
        failure retries in the background instead of failing supervisor
        startup (default `false`; defaults to `true` under
        `config :cordial, :monitor`).
    * `:stop_on_close?` — whether to stop the monitor with
      `{:shutdown, %Cordial.Error{}}` on terminal failure (default `false` for
      direct `start_link/1`; `true` via `child_spec/1`). Ignored on retryable
      outages when `:reconnect` is enabled.
    * `:trap_exit?` — whether to trap exits via
      `Process.flag(:trap_exit, true)` so orderly supervisor shutdown runs
      `terminate/2` and notifies active subscribers with `{tag, :closed}`
      (default `false` for direct `start_link/1`; `true` via `child_spec/1`).
    * `:transport` — optional `Cordial.Transport` module (default `Cordial.Transport.Socket`).
    * `:codec` — optional `Cordial.Codec` module (default `Cordial.Codec.Mux`).
  """
  @spec start_link(keyword()) :: GenServer.on_start()
  def start_link(opts \\ [])

  def start_link(opts) do
    opts = monitor_opts!(opts)

    if reconnect_enabled?(opts) do
      raise ArgumentError,
            "Cordial.Monitor.start_link/1 does not support :reconnect; " <>
              "configure :cordial, :monitor, supervise {Cordial.Monitor, opts}, " <>
              "or start Cordial.Monitor.Supervisor directly"
    end

    opts
    |> Keyword.delete(:reconnect)
    |> Keyword.put(:await_listen?, true)
    |> Keyword.put_new(:transport, Socket)
    |> Keyword.put_new(:codec, MuxCodec)
    |> Keyword.put_new(:endpoint, Socket.default_endpoint())
    |> ServerMonitor.start_link()
  end

  @doc """
  Returns the current list of attached `%Cordial.Device{}` structs tracked by
  the default `Cordial.Monitor` process.

  Equivalent to `devices(Cordial.Monitor, [])`.
  """
  @spec devices() :: {:ok, [Device.t()]} | {:error, Error.t()}
  def devices, do: devices(__MODULE__, [])

  @doc """
  Returns the current list of attached `%Cordial.Device{}` structs tracked by
  `monitor`.

  When a reconnecting monitor is currently reconnecting, returns
  `{:error, %Cordial.Error{reason: :disconnected, detail: last_error}}`.
  """
  @spec devices(GenServer.server(), keyword() | timeout()) ::
          {:ok, [Device.t()]} | {:error, Error.t()}
  def devices(monitor, opts_or_timeout \\ []) do
    timeout = timeout!(opts_or_timeout)
    safe_call(fn -> ServerMonitor.devices(monitor, timeout) end)
  end

  @doc """
  Subscribes the calling process under `tag` to the default `Cordial.Monitor`
  process.

  Equivalent to `subscribe(Cordial.Monitor, tag, [])`.
  """
  @spec subscribe(term()) :: {:ok, [Device.t()]} | {:error, Error.t()}
  def subscribe(tag), do: subscribe(__MODULE__, tag, [])

  @doc """
  Atomically returns the current device list and registers the calling process
  under `tag` to receive `{tag, {:attached, device}}`,
  `{tag, {:detached, device}}`, `{tag, :closed}`, and
  `{tag, {:error, %Cordial.Error{}}}` notifications (plus
  `{tag, {:disconnected, %Cordial.Error{}}}` and `{tag, :reconnected}` when
  `:reconnect` is enabled).

  Subscriptions are scoped by `{caller_pid, tag}` and idempotent for duplicate
  `{caller_pid, tag}` pairs. The monitor watches the calling process and cleans
  up its subscriptions automatically if it exits.

  When a reconnecting monitor is currently reconnecting, returns `{:ok, []}`
  and immediately delivers `{tag, {:disconnected, last_error}}` for new
  `{caller_pid, tag}` subscriptions.
  """
  @spec subscribe(GenServer.server(), term(), keyword() | timeout()) ::
          {:ok, [Device.t()]} | {:error, Error.t()}
  def subscribe(monitor, tag, opts_or_timeout \\ []) do
    timeout = timeout!(opts_or_timeout)
    safe_call(fn -> ServerMonitor.subscribe(monitor, tag, timeout) end)
  end

  @doc """
  Removes the calling process's subscription for `tag` from the default
  `Cordial.Monitor` process.

  Equivalent to `unsubscribe(Cordial.Monitor, tag, [])`.
  """
  @spec unsubscribe(term()) :: :ok
  def unsubscribe(tag), do: unsubscribe(__MODULE__, tag, [])

  @doc """
  Removes the calling process's subscription for `tag`.

  Idempotent if `{caller_pid, tag}` is not subscribed or if `monitor` has
  already stopped.
  """
  @spec unsubscribe(GenServer.server(), term(), keyword() | timeout()) :: :ok
  def unsubscribe(monitor, tag, opts_or_timeout \\ []) do
    timeout = timeout!(opts_or_timeout)
    Worker.ignore_gone(fn -> ServerMonitor.unsubscribe(monitor, tag, timeout) end)
  end

  @doc """
  Stops the `Cordial.Monitor` process cleanly. Idempotent if already stopped.
  """
  @spec stop(GenServer.server(), timeout()) :: :ok
  def stop(monitor, timeout \\ @default_timeout) do
    timeout = Options.timeout!(timeout)
    Worker.stop(monitor, fn -> GenServer.stop(monitor, :normal, timeout) end)
  end

  defp monitor_opts!(opts) do
    opts |> Options.validate!(:monitor) |> Options.validate_endpoint!()
  end

  defp reconnect_enabled?(opts) do
    Keyword.get(opts, :reconnect, false) != false
  end

  defp timeout!(opts) when is_list(opts), do: Options.fetch_timeout!(opts, @default_timeout)
  defp timeout!(timeout), do: Options.timeout!(timeout)

  defp safe_call(fun), do: Worker.call(fun, shutdown_error?: true)
end
