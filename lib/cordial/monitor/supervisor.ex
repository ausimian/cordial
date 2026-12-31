defmodule Cordial.Monitor.Supervisor do
  @moduledoc """
  Supervisor for a reconnecting `Cordial.Monitor`.

  Uses `:rest_for_one` to supervise two children in fixed order:

    1. A `DynamicSupervisor` (`id: Cordial.Monitor.WorkerSupervisor`) hosting
       the 0-or-1 `:temporary` `Cordial.Server.Monitor` worker, registered via
       an ETS table owned by `Cordial.Monitor.Supervisor`.
    2. `Cordial.Monitor.Coordinator` (`restart: :transient`, registered under
       `:name`, defaulting to `Cordial.Monitor`).

  Because both supervisors and workers are standard OTP behaviours visible via
  `Supervisor.which_children/1` and `DynamicSupervisor.which_children/1`,
  `:release_handler` sees every `GenServer` for hot code upgrades, the
  coordinator never calls its own parent supervisor, and orderly shutdown
  always stops the coordinator before the worker supervisor.

  `start_link/1` returns `{:ok, supervisor_pid}`. Callers interact with the
  monitor via its registered `:name` (default `Cordial.Monitor`), not the
  returned supervisor PID:

      {:ok, _sup} = Cordial.Monitor.Supervisor.start_link(name: MyApp.Monitor)
      {:ok, devices} = Cordial.Monitor.devices(MyApp.Monitor)

  Most applications should configure `config :cordial, :monitor, true` or add
  `{Cordial.Monitor, name: MyApp.DeviceMonitor, reconnect: true}` to their own
  supervision tree. Start `Cordial.Monitor.Supervisor` directly when running
  additional independent reconnecting monitors.
  """

  use Supervisor

  alias Cordial.Codec.Mux, as: MuxCodec
  alias Cordial.Machine.Backoff
  alias Cordial.Monitor.{Coordinator, WorkerRegistry}
  alias Cordial.{Options, Worker}
  alias Cordial.Server.Monitor, as: ServerMonitor
  alias Cordial.Transport.Socket

  @default_timeout 5_000
  @worker_shutdown_timeout 200
  # Registration atom for the default Coordinator process; written as a bare
  # atom to avoid a compile-time module reference cycle with `Cordial.Monitor`.
  @default_name :"Elixir.Cordial.Monitor"
  @worker_supervisor_id Cordial.Monitor.WorkerSupervisor
  @coordinator_child_id Cordial.Monitor.Coordinator
  @registry_table_key {__MODULE__, :registry_table}

  @doc """
  Returns a supervisor child specification for `Cordial.Monitor.Supervisor`.

  Validates `:monitor` options eagerly, defaults `:name` to `Cordial.Monitor`,
  and rejects `reconnect: false` or `name: nil`.
  """
  @spec child_spec(keyword()) :: Supervisor.child_spec()
  def child_spec(opts) when is_list(opts) do
    validated = validate_supervisor_opts!(opts)
    name = Keyword.fetch!(validated, :name)

    %{
      id: name,
      start: {__MODULE__, :start_link, [validated]},
      type: :supervisor,
      restart: :permanent,
      shutdown: :infinity
    }
  end

  def child_spec(_invalid) do
    raise ArgumentError, "expected a keyword list of options"
  end

  @doc """
  Starts a `Cordial.Monitor.Supervisor` managing a `Cordial.Server.Monitor`
  worker and a `Cordial.Monitor.Coordinator`.

  Returns `{:ok, supervisor_pid}`. Address the running monitor by its
  registered `:name` (default `Cordial.Monitor`), not the returned supervisor
  PID.

  Accepts the same options as `Cordial.Monitor` with `:reconnect` enabled
  (defaults to `reconnect: true` when omitted, and `:name` defaults to
  `Cordial.Monitor`; `reconnect: false` and `name: nil` raise
  `ArgumentError`). When `retry_initial?: false` (the default), connects and
  awaits `usbmuxd`'s initial `Listen` `Result` synchronously before returning
  `{:ok, sup}`, stopping the supervisor cleanly and returning
  `{:error, %Cordial.Error{}}` on failure. When `retry_initial?: true`, starts
  the coordinator immediately without blocking on initial I/O.
  """
  @spec start_link(keyword()) :: Supervisor.on_start()
  def start_link(opts \\ [])

  def start_link(opts) when is_list(opts) do
    do_start_link(opts, [])
  end

  def start_link(_invalid) do
    raise ArgumentError, "expected a keyword list of options"
  end

  @doc false
  @spec start_link_with_seams(keyword(), keyword()) :: Supervisor.on_start()
  def start_link_with_seams(opts, seam_opts) when is_list(opts) and is_list(seam_opts) do
    validate_seam_opts!(seam_opts)
    do_start_link(opts, seam_opts)
  end

  @impl Supervisor
  def init({owner, ref}) do
    # OTP's supervisor:code_change/3 re-runs init/1 with the original args;
    # reuse the existing ETS table so hot upgrades neither leak a second table
    # nor re-send {ref, table} to the original starter.
    if Process.get(@registry_table_key) == nil do
      table = :ets.new(__MODULE__, [:set, :public, read_concurrency: true])
      Process.put(@registry_table_key, table)
      Kernel.send(owner, {ref, table})
    end

    Supervisor.init([], strategy: :rest_for_one)
  end

  defp do_start_link(opts, seam_opts) do
    validated = validate_supervisor_opts!(opts)
    name = Keyword.fetch!(validated, :name)

    with :ok <- check_not_already_started(name) do
      start_supervisor(validated, name, seam_opts)
    end
  end

  defp start_supervisor(validated, name, seam_opts) do
    reconnect = Options.normalize_reconnect(Keyword.get(validated, :reconnect, true))

    {:ok, backoff} =
      Backoff.new(
        initial_delay: reconnect.initial_delay,
        max_delay: reconnect.max_delay,
        jitter_permille: reconnect.jitter_permille,
        max_attempts: reconnect.max_attempts
      )

    timeout = Keyword.get(validated, :timeout, @default_timeout)
    stop_on_close? = Keyword.get(validated, :stop_on_close?, true)
    trap_exit? = Keyword.get(validated, :trap_exit?, true)

    base_monitor_opts =
      validated
      |> Keyword.take([:transport, :codec, :endpoint, :max_frame_size, :timeout])
      |> Keyword.put_new(:transport, Socket)
      |> Keyword.put_new(:codec, MuxCodec)
      |> Keyword.put_new(:endpoint, Socket.default_endpoint())
      |> Keyword.put_new(:timeout, timeout)

    table_ref = make_ref()

    case Supervisor.start_link(__MODULE__, {self(), table_ref}) do
      {:ok, sup} ->
        table =
          receive do
            {^table_ref, tid} -> tid
          end

        worker_sup_name = {:via, WorkerRegistry, table}

        config = %{
          name: name,
          worker_sup_name: worker_sup_name,
          backoff: backoff,
          retry_initial?: reconnect.retry_initial?,
          stop_on_close?: stop_on_close?,
          trap_exit?: trap_exit?,
          timeout: timeout,
          monitor_opts: base_monitor_opts,
          timer: Keyword.get(seam_opts, :timer),
          random: Keyword.get(seam_opts, :random)
        }

        case start_children(sup, config) do
          :ok ->
            {:ok, sup}

          {:error, reason} ->
            stop_supervisor(sup)
            {:error, reason}
        end

      {:error, reason} ->
        {:error, reason}
    end
  end

  defp check_not_already_started(name) do
    case GenServer.whereis(name) do
      pid when is_pid(pid) -> {:error, {:already_started, pid}}
      nil -> :ok
    end
  end

  defp validate_supervisor_opts!(opts) do
    validated =
      opts
      |> Options.validate!(:monitor)
      |> Options.validate_endpoint!()
      |> Keyword.put_new(:name, @default_name)

    if Keyword.get(validated, :reconnect, true) == false do
      raise ArgumentError, "Cordial.Monitor.Supervisor requires :reconnect to be enabled"
    end

    if Keyword.get(validated, :name) == nil do
      Options.invalid!(:name)
    end

    validated
  end

  defp start_children(sup, config) do
    worker_sup_spec = %{
      id: @worker_supervisor_id,
      start:
        {DynamicSupervisor, :start_link, [[name: config.worker_sup_name, strategy: :one_for_one]]},
      type: :supervisor,
      restart: :permanent,
      shutdown: :infinity
    }

    with {:ok, _worker_sup} <- start_child_unwrapped(sup, worker_sup_spec),
         :ok <- maybe_start_initial_worker(config) do
      start_coordinator(sup, config)
    end
  end

  defp maybe_start_initial_worker(%{retry_initial?: true}), do: :ok

  defp maybe_start_initial_worker(config) do
    sync_monitor_opts =
      config.monitor_opts
      |> Keyword.put(:await_listen?, true)
      |> Keyword.put(:stop_on_close?, false)
      |> Keyword.put(:trap_exit?, true)

    monitor_spec = %{
      id: ServerMonitor,
      start: {ServerMonitor, :start_link, [sync_monitor_opts]},
      restart: :temporary,
      shutdown: @worker_shutdown_timeout,
      type: :worker
    }

    case DynamicSupervisor.start_child(config.worker_sup_name, monitor_spec) do
      {:ok, _monitor_pid} -> :ok
      {:error, reason} -> {:error, unwrap_child_error(reason)}
    end
  end

  defp start_coordinator(sup, config) do
    coordinator_opts = [
      name: config.name,
      worker_supervisor: config.worker_sup_name,
      monitor_opts: config.monitor_opts,
      backoff: config.backoff,
      retry_initial?: config.retry_initial?,
      stop_on_close?: config.stop_on_close?,
      trap_exit?: config.trap_exit?,
      timeout: config.timeout,
      timer: config.timer,
      random: config.random
    ]

    coordinator_spec = %{
      id: @coordinator_child_id,
      start: {Coordinator, :start_link, [coordinator_opts]},
      restart: :transient,
      shutdown: 5_000,
      type: :worker
    }

    case start_child_unwrapped(sup, coordinator_spec) do
      {:ok, _coord_pid} -> :ok
      {:error, reason} -> {:error, reason}
    end
  end

  defp start_child_unwrapped(sup, spec) do
    case Supervisor.start_child(sup, spec) do
      {:ok, pid} -> {:ok, pid}
      {:error, reason} -> {:error, unwrap_child_error(reason)}
    end
  end

  defp unwrap_child_error({:already_started, _pid} = reason), do: reason
  defp unwrap_child_error({{:already_started, _pid} = reason, _child_info}), do: reason
  defp unwrap_child_error({reason, _child_info}), do: reason
  defp unwrap_child_error(reason), do: reason

  defp stop_supervisor(sup) when is_pid(sup) do
    Process.unlink(sup)
    Worker.stop_or_kill(sup, fn -> Supervisor.stop(sup, :normal, 5_000) end)
  catch
    :exit, _ ->
      if Process.alive?(sup), do: Worker.kill(sup), else: :ok
  end

  defp validate_seam_opts!(seam_opts) do
    unless Keyword.keyword?(seam_opts) do
      raise ArgumentError, "expected a keyword list of seam options"
    end

    Enum.each(seam_opts, fn
      {:timer, nil} ->
        :ok

      {:timer, {mod, _arg}} when is_atom(mod) ->
        unless Code.ensure_loaded?(mod) and function_exported?(mod, :send_after, 4) and
                 function_exported?(mod, :cancel_timer, 2) do
          Options.invalid!(:timer)
        end

      {:timer, _invalid} ->
        Options.invalid!(:timer)

      {:random, nil} ->
        :ok

      {:random, fun} when is_function(fun, 0) ->
        :ok

      {:random, _invalid} ->
        Options.invalid!(:random)

      {key, _val} ->
        Options.invalid!(key)
    end)
  end
end
