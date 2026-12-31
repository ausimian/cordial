defmodule Cordial.Test.ManualTimer do
  @moduledoc false

  # Controllable, async-safe timer seam for deterministic Coordinator tests.
  # Pass `timer: {Cordial.Test.ManualTimer, timer_pid}` to
  # `Cordial.Monitor.Supervisor.start_link/1` to inspect scheduled delays, fire
  # retries on demand, and assert timer cancellation without sleeps.

  use GenServer

  @spec start_link(keyword()) :: GenServer.on_start()
  def start_link(opts \\ []) when is_list(opts) do
    GenServer.start_link(__MODULE__, opts)
  end

  @spec send_after(GenServer.server(), pid(), term(), non_neg_integer()) :: reference()
  def send_after(server, dest, msg, delay_ms)
      when is_pid(dest) and is_integer(delay_ms) and delay_ms >= 0 do
    GenServer.call(server, {:send_after, dest, msg, delay_ms})
  end

  @spec cancel_timer(GenServer.server(), reference()) :: :ok
  def cancel_timer(server, ref) when is_reference(ref) do
    GenServer.call(server, {:cancel_timer, ref})
  catch
    :exit, _ -> :ok
  end

  @spec fire_next(GenServer.server()) :: {:ok, non_neg_integer()} | :empty
  def fire_next(server) do
    GenServer.call(server, :fire_next)
  end

  @spec fire(GenServer.server(), reference()) :: {:ok, non_neg_integer()} | :not_found
  def fire(server, ref) when is_reference(ref) do
    GenServer.call(server, {:fire, ref})
  end

  @spec pending(GenServer.server()) :: [map()]
  def pending(server) do
    GenServer.call(server, :pending)
  end

  @spec history(GenServer.server()) :: [non_neg_integer()]
  def history(server) do
    GenServer.call(server, :history)
  end

  @spec cancelled(GenServer.server()) :: [reference()]
  def cancelled(server) do
    GenServer.call(server, :cancelled)
  end

  @impl GenServer
  def init(opts) do
    {:ok,
     %{
       notify: Keyword.get(opts, :notify),
       pending: [],
       history: [],
       cancelled: []
     }}
  end

  @impl GenServer
  def handle_call({:send_after, dest, msg, delay_ms}, _from, state) do
    ref = make_ref()
    entry = %{ref: ref, dest: dest, msg: msg, delay: delay_ms}
    maybe_notify(state.notify, {:timer_scheduled, ref, delay_ms})

    {:reply, ref,
     %{
       state
       | pending: state.pending ++ [entry],
         history: state.history ++ [delay_ms]
     }}
  end

  def handle_call({:cancel_timer, ref}, _from, state) do
    {matched, rest} = Enum.split_with(state.pending, &(&1.ref == ref))

    next_cancelled =
      if matched != [] do
        maybe_notify(state.notify, {:timer_cancelled, ref})
        state.cancelled ++ [ref]
      else
        state.cancelled
      end

    {:reply, :ok, %{state | pending: rest, cancelled: next_cancelled}}
  end

  def handle_call(:fire_next, _from, %{pending: []} = state) do
    {:reply, :empty, state}
  end

  def handle_call(:fire_next, _from, %{pending: [entry | rest]} = state) do
    Kernel.send(entry.dest, entry.msg)
    {:reply, {:ok, entry.delay}, %{state | pending: rest}}
  end

  def handle_call({:fire, ref}, _from, state) do
    case Enum.split_with(state.pending, &(&1.ref == ref)) do
      {[entry], rest} ->
        Kernel.send(entry.dest, entry.msg)
        {:reply, {:ok, entry.delay}, %{state | pending: rest}}

      {[], _} ->
        {:reply, :not_found, state}
    end
  end

  def handle_call(:pending, _from, state) do
    {:reply, state.pending, state}
  end

  def handle_call(:history, _from, state) do
    {:reply, state.history, state}
  end

  def handle_call(:cancelled, _from, state) do
    {:reply, state.cancelled, state}
  end

  defp maybe_notify(nil, _msg), do: :ok
  defp maybe_notify(pid, msg) when is_pid(pid), do: Kernel.send(pid, msg)
end
