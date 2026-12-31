defmodule Cordial.Monitor.Coordinator do
  @moduledoc false

  # Internal Layer 3 GenServer coordinating opt-in Monitor reconnection and
  # device reconciliation around `Cordial.Server.Monitor`.
  #
  # Runs under `Cordial.Monitor.Supervisor` (`strategy: :rest_for_one`) as
  # Child 2 after a `:via`-named sibling `DynamicSupervisor` (`worker_supervisor`)
  # that supervises the 0-or-1 `:temporary` `Cordial.Server.Monitor` worker.
  # Coordinator holds no reference to its parent supervisor and never calls it;
  # OTP always stops Coordinator before `worker_supervisor`.
  #
  # Acts as the sole event publisher to external subscribers, preserving atomic
  # subscribe snapshots and strict FIFO ordering from a single PID across
  # `usbmuxd` outages and restarts.

  use GenServer

  require Logger

  alias Cordial.{Device, Error, Worker}
  alias Cordial.Machine.{Backoff, DeviceRegistry}
  alias Cordial.Server.Monitor, as: ServerMonitor

  @worker_shutdown_timeout 200
  # Fixed internal GenServer.call timeout for subscribing to a local
  # `Server.Monitor` worker, independent of the user's connect `:timeout`.
  @subscribe_timeout 5_000

  @type phase :: :listening | :reconnecting | :closed
  @type subscription :: {pid(), term(), reference()}

  defstruct [
    :worker_supervisor,
    :monitor_opts,
    :backoff,
    :timer,
    :random,
    :stop_on_close?,
    :timeout,
    :retry_initial?,
    phase: :reconnecting,
    worker: nil,
    worker_mon: nil,
    worker_tag: nil,
    attempt_ref: nil,
    timer_ref: nil,
    timer_token: nil,
    registry: %DeviceRegistry{},
    subscribers: [],
    last_error: nil,
    terminal_error: nil
  ]

  @spec start_link(keyword()) :: GenServer.on_start()
  def start_link(opts) when is_list(opts) do
    gen_opts =
      case Keyword.get(opts, :name) do
        nil -> []
        name -> [name: name]
      end

    GenServer.start_link(__MODULE__, opts, gen_opts)
  end

  # ---------------------------------------------------------------------------
  # GenServer callbacks
  # ---------------------------------------------------------------------------

  @impl GenServer
  def init(opts) do
    if Keyword.get(opts, :trap_exit?, true) do
      Process.flag(:trap_exit, true)
    end

    # Keep `random` as `nil` by default rather than capturing a local fun in
    # GenServer state so OTP hot code upgrades (`check_process_code/2`) never
    # purge this process for holding a reference to old module code.
    state = %__MODULE__{
      worker_supervisor: Keyword.fetch!(opts, :worker_supervisor),
      monitor_opts: Keyword.fetch!(opts, :monitor_opts),
      backoff: Keyword.fetch!(opts, :backoff),
      timer: Keyword.get(opts, :timer),
      random: Keyword.get(opts, :random),
      stop_on_close?: Keyword.get(opts, :stop_on_close?, true),
      timeout: Keyword.get(opts, :timeout, 5_000),
      retry_initial?: Keyword.get(opts, :retry_initial?, false),
      registry: DeviceRegistry.new(),
      subscribers: []
    }

    if state.retry_initial? do
      {:ok, %{state | phase: :reconnecting, last_error: nil}, {:continue, :adopt_or_reconnect}}
    else
      init_adopt_or_reconnect(state)
    end
  end

  @impl GenServer
  def handle_continue(:adopt_or_reconnect, state) do
    case live_worker_pids(state.worker_supervisor) do
      [worker_pid] ->
        adopt_or_recover_async(state, worker_pid)

      _none_or_multiple ->
        start_attempt(state)
    end
  end

  def handle_continue(:reconnect, state) do
    start_attempt(state)
  end

  def handle_continue({:terminal_error, %Error{} = err}, state) do
    finish_terminal(state, err)
  end

  @impl GenServer
  def handle_call(:devices, _from, %__MODULE__{phase: :listening} = state) do
    {:reply, {:ok, DeviceRegistry.list(state.registry)}, state}
  end

  def handle_call(:devices, _from, %__MODULE__{phase: :reconnecting} = state) do
    {:reply, {:error, Error.new(:disconnected, state.last_error)}, state}
  end

  def handle_call(:devices, _from, %__MODULE__{phase: :closed} = state) do
    {:reply, {:error, closed_error(state)}, state}
  end

  def handle_call(
        {:subscribe, tag},
        {caller_pid, _call_ref},
        %__MODULE__{phase: :listening} = state
      ) do
    devices = DeviceRegistry.list(state.registry)

    if has_subscription?(state.subscribers, caller_pid, tag) do
      {:reply, {:ok, devices}, state}
    else
      mon_ref = Process.monitor(caller_pid)

      {:reply, {:ok, devices},
       %{state | subscribers: [{caller_pid, tag, mon_ref} | state.subscribers]}}
    end
  end

  def handle_call(
        {:subscribe, tag},
        {caller_pid, _call_ref},
        %__MODULE__{phase: :reconnecting} = state
      ) do
    if has_subscription?(state.subscribers, caller_pid, tag) do
      {:reply, {:ok, []}, state}
    else
      mon_ref = Process.monitor(caller_pid)
      Kernel.send(caller_pid, {tag, {:disconnected, disconnect_error(state)}})

      {:reply, {:ok, []},
       %{state | subscribers: [{caller_pid, tag, mon_ref} | state.subscribers]}}
    end
  end

  def handle_call({:subscribe, _tag}, _from, %__MODULE__{phase: :closed} = state) do
    {:reply, {:error, closed_error(state)}, state}
  end

  def handle_call({:unsubscribe, tag}, {caller_pid, _call_ref}, state) do
    case pop_subscription(state.subscribers, caller_pid, tag) do
      {:ok, mon_ref, next_subs} ->
        Process.demonitor(mon_ref, [:flush])
        {:reply, :ok, %{state | subscribers: next_subs}}

      :not_found ->
        {:reply, :ok, state}
    end
  end

  @impl GenServer
  def handle_info(
        {:reconnect_timer, token},
        %__MODULE__{phase: :reconnecting, timer_token: token} = state
      ) do
    start_attempt(%{state | timer_ref: nil, timer_token: nil})
  end

  def handle_info({:reconnect_timer, _stale}, state) do
    {:noreply, state}
  end

  def handle_info(
        {ref, :connected},
        %__MODULE__{phase: :reconnecting, attempt_ref: ref, worker: worker} = state
      )
      when is_pid(worker) do
    worker_tag = make_ref()

    case call_worker_subscribe(worker, worker_tag, @subscribe_timeout) do
      {:ok, coalesced_devices} ->
        sorted_devices = Enum.sort_by(coalesced_devices, & &1.id)

        registry =
          Enum.reduce(sorted_devices, DeviceRegistry.new(), fn dev, reg ->
            DeviceRegistry.attach(reg, dev)
          end)

        broadcast(state.subscribers, :reconnected)

        Enum.each(sorted_devices, fn dev ->
          broadcast(state.subscribers, {:attached, dev})
        end)

        {:noreply,
         %{
           state
           | phase: :listening,
             worker_tag: worker_tag,
             attempt_ref: nil,
             last_error: nil,
             backoff: Backoff.reset(state.backoff),
             registry: registry
         }}

      {:error, %Error{} = err} ->
        handle_attempt_failure(state, err)
    end
  end

  def handle_info(
        {ref, {:connect_error, %Error{} = err}},
        %__MODULE__{phase: :reconnecting, attempt_ref: ref} = state
      ) do
    handle_attempt_failure(state, err)
  end

  def handle_info(
        {tag, {:attached, %Device{} = device}},
        %__MODULE__{phase: :listening, worker_tag: tag} = state
      ) do
    next_reg = DeviceRegistry.attach(state.registry, device)
    broadcast(state.subscribers, {:attached, device})
    {:noreply, %{state | registry: next_reg}}
  end

  def handle_info(
        {tag, {:detached, %Device{} = device}},
        %__MODULE__{phase: :listening, worker_tag: tag} = state
      ) do
    {_removed, next_reg} = DeviceRegistry.detach(state.registry, device.id)
    broadcast(state.subscribers, {:detached, device})
    {:noreply, %{state | registry: next_reg}}
  end

  def handle_info({tag, :closed}, %__MODULE__{phase: :listening, worker_tag: tag} = state) do
    handle_stream_loss(state, Error.new(:closed))
  end

  def handle_info(
        {tag, {:error, %Error{} = err}},
        %__MODULE__{phase: :listening, worker_tag: tag} = state
      ) do
    handle_stream_loss(state, err)
  end

  def handle_info(
        {:DOWN, mon_ref, :process, pid, reason},
        %__MODULE__{worker: pid, worker_mon: mon_ref} = state
      ) do
    cleared = %{state | worker: nil, worker_mon: nil, worker_tag: nil, attempt_ref: nil}

    cond do
      state.phase == :listening ->
        handle_stream_loss(cleared, exit_reason_to_error(reason))

      state.phase == :reconnecting and state.attempt_ref != nil ->
        handle_attempt_failure(cleared, exit_reason_to_error(reason))

      true ->
        {:noreply, cleared}
    end
  end

  def handle_info({:DOWN, mon_ref, :process, pid, _reason}, state) do
    if has_monitor?(state.subscribers, pid, mon_ref) do
      next_subs = remove_pid_subscriptions(state.subscribers, pid, mon_ref)
      {:noreply, %{state | subscribers: next_subs}}
    else
      {:noreply, state}
    end
  end

  def handle_info(_other, state) do
    {:noreply, state}
  end

  @impl GenServer
  def terminate(_reason, %__MODULE__{} = state) do
    cancel_timer(state)

    # Notify and demonitor subscribers BEFORE stopping the worker so even an
    # abnormal error while closing a custom transport cannot suppress :closed.
    if state.phase != :closed do
      notify_and_demonitor(state.subscribers, :closed)
    end

    stop_worker_on_terminate(state)
    :ok
  end

  # ---------------------------------------------------------------------------
  # Lifecycle & reconnection transitions
  # ---------------------------------------------------------------------------

  defp init_adopt_or_reconnect(state) do
    case live_worker_pids(state.worker_supervisor) do
      [worker_pid] ->
        adopt_worker_in_init(state, worker_pid)

      _none_or_multiple ->
        {:ok, %{state | phase: :reconnecting, last_error: nil}, {:continue, :reconnect}}
    end
  end

  defp adopt_worker_in_init(state, monitor_pid) do
    worker_mon = Process.monitor(monitor_pid)
    worker_tag = make_ref()

    case call_worker_subscribe(monitor_pid, worker_tag, @subscribe_timeout) do
      {:ok, devices} ->
        {:ok, adopted_listening_state(state, monitor_pid, worker_mon, worker_tag, devices)}

      {:error, %Error{} = err} ->
        Process.demonitor(worker_mon, [:flush])

        if Backoff.retryable?(err) do
          {:ok, %{state | phase: :reconnecting, last_error: err}, {:continue, :reconnect}}
        else
          {:ok, %{state | phase: :reconnecting, last_error: err},
           {:continue, {:terminal_error, err}}}
        end
    end
  end

  defp adopt_or_recover_async(state, monitor_pid) do
    worker_mon = Process.monitor(monitor_pid)
    worker_tag = make_ref()

    case call_worker_subscribe(monitor_pid, worker_tag, @subscribe_timeout) do
      {:ok, devices} ->
        {:noreply, adopted_listening_state(state, monitor_pid, worker_mon, worker_tag, devices)}

      {:error, %Error{} = err} ->
        Process.demonitor(worker_mon, [:flush])

        if Backoff.retryable?(err) do
          start_attempt(%{state | last_error: err})
        else
          finish_terminal(state, err)
        end
    end
  end

  defp adopted_listening_state(state, monitor_pid, worker_mon, worker_tag, devices) do
    registry =
      Enum.reduce(devices, DeviceRegistry.new(), fn dev, reg ->
        DeviceRegistry.attach(reg, dev)
      end)

    %{
      state
      | phase: :listening,
        worker: monitor_pid,
        worker_mon: worker_mon,
        worker_tag: worker_tag,
        registry: registry,
        last_error: nil
    }
  end

  defp start_attempt(%__MODULE__{} = state) do
    state = cleanup_workers(state)
    attempt_ref = make_ref()

    worker_opts =
      state.monitor_opts
      |> Keyword.put(:await_listen?, true)
      |> Keyword.put(:stop_on_close?, false)
      |> Keyword.put(:trap_exit?, true)
      |> Keyword.put(:connect_notify, {self(), attempt_ref})

    child_spec = %{
      id: ServerMonitor,
      start: {ServerMonitor, :start_link, [worker_opts]},
      restart: :temporary,
      shutdown: @worker_shutdown_timeout,
      type: :worker
    }

    case start_worker_child(state.worker_supervisor, child_spec) do
      {:ok, pid} ->
        mon_ref = Process.monitor(pid)
        {:noreply, %{state | worker: pid, worker_mon: mon_ref, attempt_ref: attempt_ref}}

      {:error, reason} ->
        handle_attempt_failure(state, unwrap_start_error(reason))
    end
  end

  defp handle_stream_loss(%__MODULE__{} = state, %Error{} = err) do
    state =
      state
      |> cleanup_workers()
      |> Map.put(:registry, DeviceRegistry.new())

    if Backoff.retryable?(err) do
      case Backoff.next_delay(state.backoff, sample_permille(state.random)) do
        {:ok, delay_ms, next_backoff} ->
          broadcast(state.subscribers, {:disconnected, err})
          next_state = schedule_retry(state, next_backoff, err, delay_ms)
          {:noreply, next_state}

        :exhausted ->
          finish_terminal(state, Error.new(:reconnect_exhausted, err))
      end
    else
      finish_terminal(state, err)
    end
  end

  defp handle_attempt_failure(%__MODULE__{} = state, %Error{} = err) do
    state = cleanup_workers(state)

    if Backoff.retryable?(err) do
      case Backoff.next_delay(state.backoff, sample_permille(state.random)) do
        {:ok, delay_ms, next_backoff} ->
          next_state = schedule_retry(state, next_backoff, err, delay_ms)
          {:noreply, next_state}

        :exhausted ->
          finish_terminal(state, Error.new(:reconnect_exhausted, err))
      end
    else
      finish_terminal(state, err)
    end
  end

  defp schedule_retry(state, next_backoff, err, delay_ms) do
    cancel_timer(state)
    token = make_ref()
    timer_ref = send_after(state.timer, self(), {:reconnect_timer, token}, delay_ms)

    %{
      state
      | phase: :reconnecting,
        backoff: next_backoff,
        last_error: err,
        timer_ref: timer_ref,
        timer_token: token
    }
  end

  defp finish_terminal(state, %Error{} = err) do
    cancel_timer(state)
    state = cleanup_workers(state)

    outcome = if state.stop_on_close?, do: "stopped", else: "entered closed state"
    Logger.error("Cordial.Monitor #{outcome} after terminal error: #{Exception.message(err)}")

    notify_and_demonitor(state.subscribers, {:error, err})

    closed_state = %{
      state
      | phase: :closed,
        registry: DeviceRegistry.new(),
        subscribers: [],
        timer_ref: nil,
        timer_token: nil,
        last_error: err,
        terminal_error: err
    }

    if closed_state.stop_on_close? do
      {:stop, {:shutdown, err}, closed_state}
    else
      {:noreply, closed_state}
    end
  end

  defp cleanup_workers(%__MODULE__{} = state) do
    if is_reference(state.worker_mon) do
      Process.demonitor(state.worker_mon, [:flush])
    end

    worker_pids =
      state.worker_supervisor
      |> live_worker_pids()
      |> maybe_prepend_pid(state.worker)
      |> Enum.uniq()

    Enum.each(worker_pids, &terminate_worker_child(state.worker_supervisor, &1))

    %{state | worker: nil, worker_mon: nil, worker_tag: nil, attempt_ref: nil}
  end

  defp stop_worker_on_terminate(%__MODULE__{worker: nil}), do: :ok

  defp stop_worker_on_terminate(%__MODULE__{
         worker: worker,
         worker_mon: worker_mon,
         worker_supervisor: worker_sup
       })
       when is_pid(worker) do
    if is_reference(worker_mon) do
      Process.demonitor(worker_mon, [:flush])
    end

    terminate_worker_child(worker_sup, worker)
  end

  defp terminate_worker_child(worker_sup, worker) when is_pid(worker) do
    case DynamicSupervisor.terminate_child(worker_sup, worker) do
      :ok -> :ok
      {:error, :not_found} -> stop_worker_fallback(worker)
    end
  catch
    :exit, _ -> stop_worker_fallback(worker)
  end

  defp stop_worker_fallback(worker) when is_pid(worker) do
    Worker.stop_or_kill(worker, fn ->
      GenServer.stop(worker, :normal, @worker_shutdown_timeout)
    end)
  catch
    :exit, _ ->
      if Process.alive?(worker), do: Worker.kill(worker), else: :ok
  end

  defp start_worker_child(worker_sup, child_spec) do
    DynamicSupervisor.start_child(worker_sup, child_spec)
  catch
    :exit, reason -> {:error, reason}
  end

  defp live_worker_pids(worker_sup) do
    for {_id, pid, _type, _mods} <- DynamicSupervisor.which_children(worker_sup),
        is_pid(pid),
        do: pid
  catch
    :exit, _ -> []
  end

  defp maybe_prepend_pid(pids, pid) when is_pid(pid), do: [pid | pids]
  defp maybe_prepend_pid(pids, _nil), do: pids

  # ---------------------------------------------------------------------------
  # Worker call & timer / random seams
  # ---------------------------------------------------------------------------

  defp call_worker_subscribe(worker, worker_tag, timeout) do
    ServerMonitor.subscribe(worker, worker_tag, timeout)
  catch
    :exit, {:timeout, _} -> {:error, Error.new(:timeout)}
    :exit, {{:shutdown, %Error{} = err}, _} -> {:error, err}
    :exit, {:noproc, _} -> {:error, Error.new(:closed)}
    :exit, {:normal, _} -> {:error, Error.new(:closed)}
    :exit, {:shutdown, _} -> {:error, Error.new(:closed)}
    :exit, {{:shutdown, _}, _} -> {:error, Error.new(:closed)}
    :exit, {reason, _} -> {:error, Error.new(:transport_error, reason)}
    :exit, reason -> {:error, Error.new(:transport_error, reason)}
  end

  defp send_after(nil, dest, msg, delay_ms) do
    Process.send_after(dest, msg, delay_ms)
  end

  defp send_after({mod, arg}, dest, msg, delay_ms) do
    mod.send_after(arg, dest, msg, delay_ms)
  end

  defp cancel_timer(%__MODULE__{timer_ref: nil}), do: :ok

  defp cancel_timer(%__MODULE__{timer: nil, timer_ref: ref}) do
    _ = Process.cancel_timer(ref, info: false)
    :ok
  end

  defp cancel_timer(%__MODULE__{timer: {mod, arg}, timer_ref: ref}) do
    _ = mod.cancel_timer(arg, ref)
    :ok
  end

  defp sample_permille(nil), do: :rand.uniform(1001) - 1

  defp sample_permille(random_fn) when is_function(random_fn, 0) do
    val = random_fn.()

    cond do
      is_integer(val) and val >= 0 and val <= 1000 -> val
      is_integer(val) and val < 0 -> 0
      is_integer(val) -> 1000
      true -> 0
    end
  end

  # ---------------------------------------------------------------------------
  # Error & subscription helpers
  # ---------------------------------------------------------------------------

  defp disconnect_error(%__MODULE__{last_error: %Error{} = err}), do: err
  defp disconnect_error(_state), do: Error.new(:disconnected)

  defp closed_error(%__MODULE__{terminal_error: %Error{} = err}), do: err
  defp closed_error(_state), do: Error.new(:closed)

  defp exit_reason_to_error({:shutdown, %Error{} = err}), do: err
  defp exit_reason_to_error(:normal), do: Error.new(:closed)
  defp exit_reason_to_error(reason), do: Error.new(:transport_error, reason)

  defp unwrap_start_error({:already_started, pid}), do: Error.new(:already_started, pid)
  defp unwrap_start_error({{:already_started, pid}, _child}), do: Error.new(:already_started, pid)
  defp unwrap_start_error({%Error{} = err, _child}), do: err
  defp unwrap_start_error(%Error{} = err), do: err
  defp unwrap_start_error({reason, _child}), do: Error.from_reason(reason)
  defp unwrap_start_error(reason), do: Error.from_reason(reason)

  defp broadcast([], _event), do: :ok

  defp broadcast([{pid, tag, _mon_ref} | rest], event) do
    Kernel.send(pid, {tag, event})
    broadcast(rest, event)
  end

  defp notify_and_demonitor([], _event), do: :ok

  defp notify_and_demonitor([{pid, tag, mon_ref} | rest], event) do
    Kernel.send(pid, {tag, event})
    Process.demonitor(mon_ref, [:flush])
    notify_and_demonitor(rest, event)
  end

  defp has_subscription?([], _pid, _tag), do: false
  defp has_subscription?([{pid, tag, _mon_ref} | _rest], pid, tag), do: true
  defp has_subscription?([_other | rest], pid, tag), do: has_subscription?(rest, pid, tag)

  defp pop_subscription([], _pid, _tag), do: :not_found
  defp pop_subscription([{pid, tag, mon_ref} | rest], pid, tag), do: {:ok, mon_ref, rest}

  defp pop_subscription([entry | rest], pid, tag) do
    case pop_subscription(rest, pid, tag) do
      {:ok, mon_ref, next_rest} -> {:ok, mon_ref, [entry | next_rest]}
      :not_found -> :not_found
    end
  end

  defp has_monitor?([], _pid, _mon_ref), do: false
  defp has_monitor?([{pid, _tag, mon_ref} | _rest], pid, mon_ref), do: true
  defp has_monitor?([_other | rest], pid, mon_ref), do: has_monitor?(rest, pid, mon_ref)

  defp remove_pid_subscriptions([], _pid, _fired_ref), do: []

  defp remove_pid_subscriptions([{pid, _tag, fired_ref} | rest], pid, fired_ref) do
    remove_pid_subscriptions(rest, pid, fired_ref)
  end

  defp remove_pid_subscriptions([{pid, _tag, other_ref} | rest], pid, fired_ref) do
    Process.demonitor(other_ref, [:flush])
    remove_pid_subscriptions(rest, pid, fired_ref)
  end

  defp remove_pid_subscriptions([entry | rest], pid, fired_ref) do
    [entry | remove_pid_subscriptions(rest, pid, fired_ref)]
  end
end
