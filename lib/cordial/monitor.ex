defmodule Cordial.Monitor do
  @moduledoc """
  Opt-in hotplug monitor wrapping `Cordial.Server.Monitor`.

  Maintains a persistent `usbmuxd` `Listen` stream and broadcasts device
  attach/detach and terminal stream lifecycle events to subscribed processes:

      {tag, {:attached, %Cordial.Device{}}}
      {tag, {:detached, %Cordial.Device{}}}
      {tag, :closed}
      {tag, {:error, %Cordial.Error{}}}

  During startup, `Cordial.Monitor` connects to `usbmuxd`, sends `Listen`, and
  waits for the initial `Listen` `Result` acknowledgement (bounded by
  `:timeout`, default `5_000` ms) before reporting `{:ok, pid}`. If `usbmuxd`
  rejects `Listen`, closes the stream, sends a malformed response, or does not
  respond in time, `init/1` stops with `%Cordial.Error{}` (preserving
  `:usbmux_error` and its detail) rather than reporting success before the
  stream is established. As with connect failures under `GenServer.start_link/3`,
  supervisors and exit-trapping callers receive `{:error, %Cordial.Error{}}`,
  while a non-trapping linked caller exits with `%Cordial.Error{}` (except when
  the `start_link/3` fallback timer fires for a custom transport that ignores
  its timeout, in which case `{:error, %Cordial.Error{reason: :timeout}}` is
  returned directly).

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
  `false`. Linked callers that do not trap exits stay alive to handle stream
  closure notifications, and a short-lived starter process (such as a `Task`)
  exiting `:normal` leaves the monitor running. With `trap_exit?: false`, any
  non-`:normal` exit signal from a linked process terminates the monitor
  immediately without running `terminate/2`, so subscribers will not receive
  `{tag, :closed}` and should `Process.monitor/1` the monitor if they need to
  detect linked termination. Pass `stop_on_close?: true` or `trap_exit?: true`
  to opt in (for example, in a custom child specification that calls
  `start_link/1` directly).

  `Cordial.Monitor` is caller-supervised and is never started by `:cordial`'s
  own application tree, so your supervision tree controls its lifetime and
  shutdown ordering. Add `Cordial.Monitor` to your own supervision tree when
  you want live hotplug notifications:

      children = [
        {Cordial.Monitor, name: MyApp.DeviceMonitor}
      ]
  """

  alias Cordial.Codec.Mux, as: MuxCodec
  alias Cordial.{Device, Error, Options, Worker}
  alias Cordial.Server.Monitor, as: ServerMonitor
  alias Cordial.Transport.Socket

  @default_timeout 5_000

  @doc """
  Returns a supervisor child specification for `Cordial.Monitor`.

  Startup awaits `usbmuxd`'s initial `Listen` `Result` acknowledgement
  (bounded by `:timeout`, default `5_000` ms), so `Listen` rejections
  (`:usbmux_error`), premature closure, framing errors, and startup timeouts
  fail child startup in `init/1` with `%Cordial.Error{}` instead of reporting
  startup success and exiting before callers can observe the error. Note that
  startup failures during an automatic `:transient` restart (after an abnormal
  crash) fail `init/1` and therefore count against the supervisor's restart
  intensity.

  Enables `stop_on_close?: true` and `trap_exit?: true` by default and uses
  `restart: :transient`. Post-startup terminal `usbmuxd` stream closures stop
  the worker with `{:shutdown, %Cordial.Error{}}` without exhausting the
  supervisor's restart intensity during `usbmuxd` outages, orderly supervisor
  shutdown (such as `Supervisor.terminate_child/2`) runs `terminate/2` to
  notify active subscribers with `{tag, :closed}`, and unexpected crashes are
  restarted automatically.

  Callers can restart the child with `Supervisor.restart_child/2`, pass
  `stop_on_close?: false` to keep the worker alive in `:closed`, pass
  `trap_exit?: false` to opt out of exit trapping, or override `:restart` on a
  dedicated supervisor when needed. Custom child specifications that invoke
  `start_link/1` directly instead of `child_spec/1` must pass
  `trap_exit?: true` explicitly to receive `{tag, :closed}` notifications on
  supervisor shutdown.
  """
  @spec child_spec(keyword()) :: Supervisor.child_spec()
  def child_spec(opts) do
    opts = monitor_opts!(opts)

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

  @doc """
  Starts a `Cordial.Monitor` process linked to the caller.

  Connects to `usbmuxd`, sends `Listen`, and waits for the initial `Listen`
  `Result` acknowledgement (bounded by `:timeout`, default `5_000` ms) before
  returning `{:ok, pid}`. If `usbmuxd` rejects `Listen`, closes early, sends a
  malformed response, or times out, `init/1` stops with `%Cordial.Error{}`
  (returning `{:error, %Cordial.Error{}}` to supervisors and exit-trapping
  callers, or exiting a non-trapping linked caller with `%Cordial.Error{}`; if
  a custom transport ignores its timeout and OTP's `start_link/3` timer fires,
  `{:error, %Cordial.Error{reason: :timeout}}` is returned directly).

  ## Options

    * `:endpoint` — `usbmuxd` endpoint (default `{:local, "/var/run/usbmuxd"}`).
    * `:timeout` — startup budget in milliseconds or `:infinity` for connecting
      and awaiting the initial `Listen` `Result` (default `5_000`). `0`
      succeeds only if the transport responds without waiting; `:infinity`
      disables the startup deadline (under supervision with `trap_exit?: true`,
      a stalled `usbmuxd` blocks supervisor startup until killed).
    * `:name` — optional `GenServer` registration name.
    * `:max_frame_size` — optional maximum `usbmuxd` frame size in bytes.
    * `:stop_on_close?` — whether to stop the monitor with
      `{:shutdown, %Cordial.Error{}}` on terminal stream closure (default
      `false` for direct `start_link/1` calls; `true` via `child_spec/1`).
    * `:trap_exit?` — whether to trap exits via
      `Process.flag(:trap_exit, true)` so orderly supervisor shutdown runs
      `terminate/2` and notifies active subscribers with `{tag, :closed}`
      (default `false` for direct `start_link/1` calls; `true` via
      `child_spec/1`). With `false`, a short-lived starter process exiting
      `:normal` leaves the monitor running, while a non-`:normal` exit signal
      from a linked process terminates the monitor without running
      `terminate/2` or delivering `{tag, :closed}` (subscribers should
      `Process.monitor/1` the monitor to detect this, and custom child specs
      calling `start_link/1` directly should pass `trap_exit?: true`).
    * `:transport` — optional `Cordial.Transport` module (default `Cordial.Transport.Socket`).
    * `:codec` — optional `Cordial.Codec` module (default `Cordial.Codec.Mux`).
  """
  @spec start_link(keyword()) :: GenServer.on_start()
  def start_link(opts \\ [])

  def start_link(opts) do
    opts
    |> monitor_opts!()
    |> Keyword.put(:await_listen?, true)
    |> Keyword.put_new(:transport, Socket)
    |> Keyword.put_new(:codec, MuxCodec)
    |> Keyword.put_new(:endpoint, Socket.default_endpoint())
    |> ServerMonitor.start_link()
  end

  @doc """
  Returns the current list of attached `%Cordial.Device{}` structs tracked by
  `monitor`.
  """
  @spec devices(GenServer.server(), keyword() | timeout()) ::
          {:ok, [Device.t()]} | {:error, Error.t()}
  def devices(monitor, opts_or_timeout \\ []) do
    timeout = timeout!(opts_or_timeout)
    safe_call(fn -> ServerMonitor.devices(monitor, timeout) end)
  end

  @doc """
  Atomically returns the current device list and registers the calling process
  under `tag` to receive `{tag, {:attached, device}}`,
  `{tag, {:detached, device}}`, `{tag, :closed}`, and
  `{tag, {:error, %Cordial.Error{}}}` notifications.

  Subscriptions are scoped by `{caller_pid, tag}` and idempotent for duplicate
  `{caller_pid, tag}` pairs. The monitor watches the calling process and cleans
  up its subscriptions automatically if it exits.
  """
  @spec subscribe(GenServer.server(), term(), keyword() | timeout()) ::
          {:ok, [Device.t()]} | {:error, Error.t()}
  def subscribe(monitor, tag, opts_or_timeout \\ []) do
    timeout = timeout!(opts_or_timeout)
    safe_call(fn -> ServerMonitor.subscribe(monitor, tag, timeout) end)
  end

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

  defp timeout!(opts) when is_list(opts), do: Options.fetch_timeout!(opts, @default_timeout)
  defp timeout!(timeout), do: Options.timeout!(timeout)

  defp safe_call(fun), do: Worker.call(fun, shutdown_error?: true)
end
