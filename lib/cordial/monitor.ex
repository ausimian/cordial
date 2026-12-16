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

  Add `Cordial.Monitor` to your own supervision tree when you want live
  hotplug notifications:

      children = [
        {Cordial.Monitor, name: MyApp.DeviceMonitor}
      ]
  """

  alias Cordial.{Device, Error}
  alias Cordial.Codec.Mux, as: MuxCodec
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
  def child_spec(opts) when is_list(opts) do
    start_opts =
      if Keyword.keyword?(opts) do
        Keyword.put_new(opts, :stop_on_close?, true)
      else
        opts
      end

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

  def start_link(opts) when is_list(opts) do
    if Keyword.keyword?(opts) do
      server_opts =
        opts
        |> Keyword.put_new(:transport, Socket)
        |> Keyword.put_new(:codec, MuxCodec)
        |> Keyword.put_new(:endpoint, Socket.default_endpoint())

      ServerMonitor.start_link(server_opts)
    else
      {:error, Error.new(:invalid_option, opts)}
    end
  end

  def start_link(invalid) do
    {:error, Error.new(:invalid_option, invalid)}
  end

  @doc """
  Returns the current list of attached `%Cordial.Device{}` structs tracked by
  `monitor`.
  """
  @spec devices(GenServer.server(), keyword() | timeout()) ::
          {:ok, [Device.t()]} | {:error, Error.t()}
  def devices(monitor, opts_or_timeout \\ []) do
    with {:ok, timeout} <- extract_timeout(opts_or_timeout) do
      safe_call(fn -> ServerMonitor.devices(monitor, timeout) end)
    end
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
    with {:ok, timeout} <- extract_timeout(opts_or_timeout) do
      safe_call(fn -> ServerMonitor.subscribe(monitor, tag, timeout) end)
    end
  end

  @doc """
  Removes the calling process's subscription for `tag`.

  Idempotent if `{caller_pid, tag}` is not subscribed or if `monitor` has
  already stopped.
  """
  @spec unsubscribe(GenServer.server(), term(), keyword() | timeout()) :: :ok
  def unsubscribe(monitor, tag, opts_or_timeout \\ []) do
    timeout =
      case extract_timeout(opts_or_timeout) do
        {:ok, t} -> t
        {:error, _} -> @default_timeout
      end

    try do
      ServerMonitor.unsubscribe(monitor, tag, timeout)
    catch
      :exit, {:noproc, _} -> :ok
      :exit, {:normal, _} -> :ok
      :exit, {:shutdown, _} -> :ok
      :exit, {{:shutdown, _}, _} -> :ok
      :exit, {{:nodedown, _}, _} -> :ok
    end
  end

  @doc """
  Stops the `Cordial.Monitor` process cleanly. Idempotent if already stopped.
  """
  @spec stop(GenServer.server(), timeout()) :: :ok
  def stop(monitor, timeout \\ @default_timeout) do
    case monitor do
      {name, target_node}
      when is_atom(name) and is_atom(target_node) and target_node != node() ->
        if Node.alive?() do
          do_stop(monitor, timeout)
        else
          :ok
        end

      _ ->
        do_stop(monitor, timeout)
    end
  end

  defp do_stop(monitor, timeout) do
    try do
      GenServer.stop(monitor, :normal, timeout)
    catch
      :exit, {:noproc, _} -> :ok
      :exit, {:normal, _} -> :ok
      :exit, {:shutdown, _} -> :ok
      :exit, {{:shutdown, _}, _} -> :ok
      :exit, {{:nodedown, _}, _} -> :ok
    end
  end

  defp extract_timeout(opts) when is_list(opts) do
    if Keyword.keyword?(opts) do
      validate_timeout(Keyword.get(opts, :timeout, @default_timeout))
    else
      {:error, Error.new(:invalid_option, opts)}
    end
  end

  defp extract_timeout(timeout), do: validate_timeout(timeout)

  defp validate_timeout(:infinity), do: {:ok, :infinity}
  defp validate_timeout(t) when is_integer(t) and t >= 0, do: {:ok, t}
  defp validate_timeout(invalid), do: {:error, Error.new(:invalid_option, {:timeout, invalid})}

  defp safe_call(fun) do
    try do
      fun.()
    catch
      :exit, {:timeout, _} -> {:error, Error.new(:timeout)}
      :exit, {:noproc, _} -> {:error, Error.new(:closed)}
      :exit, {:normal, _} -> {:error, Error.new(:closed)}
      :exit, {:shutdown, _} -> {:error, Error.new(:closed)}
      :exit, {{:shutdown, %Error{} = err}, _} -> {:error, err}
      :exit, {{:shutdown, _}, _} -> {:error, Error.new(:closed)}
      :exit, {{:nodedown, _}, _} -> {:error, Error.new(:closed)}
    end
  end
end
