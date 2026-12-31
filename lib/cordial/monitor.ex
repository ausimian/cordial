defmodule Cordial.Monitor do
  @moduledoc """
  Opt-in hotplug monitor wrapping `Cordial.Server.Monitor`.

  Maintains a persistent `usbmuxd` `Listen` stream and broadcasts device
  attach/detach and terminal stream lifecycle events to subscribed processes:

      {tag, {:attached, %Cordial.Device{}}}
      {tag, {:detached, %Cordial.Device{}}}
      {tag, :closed}
      {tag, {:error, %Cordial.Error{}}}

  When the underlying `usbmuxd` stream closes or fails, `Cordial.Monitor`
  delivers a single terminal notification to every current subscriber and
  demonitors them. When started via `child_spec/1` under a supervision tree,
  `:stop_on_close?` defaults to `true` and `restart: :transient` is used so
  the worker stops with `{:shutdown, %Cordial.Error{}}` without exhausting the
  supervisor's restart budget during `usbmuxd` outages, while unexpected
  crashes are restarted automatically. Direct `start_link/1` calls default
  `:stop_on_close?` to `false` so linked callers that do not trap exits stay
  alive to handle the terminal notification (pass `stop_on_close?: true` to opt
  in).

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

  Enables `stop_on_close?: true` by default and uses `restart: :transient` so
  terminal `usbmuxd` stream closures (`{:shutdown, %Cordial.Error{}}`) stop
  cleanly without exhausting the supervisor's restart intensity during `usbmuxd`
  outages, while unexpected crashes are restarted automatically. Callers can
  restart the child with `Supervisor.restart_child/2`, pass
  `stop_on_close?: false` to keep the worker alive in `:closed`, or override
  `:restart` on a dedicated supervisor when needed.
  """
  @spec child_spec(keyword()) :: Supervisor.child_spec()
  def child_spec(opts) do
    opts = monitor_opts!(opts)
    start_opts = Keyword.put_new(opts, :stop_on_close?, true)

    %{
      id: Keyword.get(opts, :name, __MODULE__),
      start: {__MODULE__, :start_link, [start_opts]},
      restart: :transient
    }
  end

  @doc """
  Starts a `Cordial.Monitor` process linked to the caller.

  ## Options

    * `:endpoint` — `usbmuxd` endpoint (default `{:local, "/var/run/usbmuxd"}`).
    * `:name` — optional `GenServer` registration name.
    * `:max_frame_size` — optional maximum `usbmuxd` frame size in bytes.
    * `:stop_on_close?` — whether to stop the monitor with
      `{:shutdown, %Cordial.Error{}}` on terminal stream closure (default
      `false` for direct `start_link/1` calls; `true` via `child_spec/1`).
    * `:transport` — optional `Cordial.Transport` module (default `Cordial.Transport.Socket`).
    * `:codec` — optional `Cordial.Codec` module (default `Cordial.Codec.Mux`).
  """
  @spec start_link(keyword()) :: GenServer.on_start()
  def start_link(opts \\ [])

  def start_link(opts) do
    opts
    |> monitor_opts!()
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
