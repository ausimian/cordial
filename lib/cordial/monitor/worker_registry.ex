defmodule Cordial.Monitor.WorkerRegistry do
  @moduledoc false

  # Minimal OTP `:via` registry backed by a single-slot ETS table owned by
  # `Cordial.Monitor.Supervisor`. Gives the internal worker `DynamicSupervisor`
  # a stable addressable name across `:rest_for_one` restarts without dynamic
  # atoms, extra processes, or parent-supervisor lookups.

  @key :worker_supervisor

  @spec register_name(:ets.table(), pid()) :: :yes | :no
  def register_name(table, pid) when is_pid(pid) do
    case lookup_live(table) do
      :undefined ->
        :ets.insert(table, {@key, pid})
        :yes

      ^pid ->
        :yes

      _other_live_pid ->
        :no
    end
  catch
    :error, :badarg -> :no
  end

  @spec unregister_name(:ets.table()) :: :ok
  def unregister_name(table) do
    :ets.delete(table, @key)
    :ok
  catch
    :error, :badarg -> :ok
  end

  @spec whereis_name(:ets.table()) :: pid() | :undefined
  def whereis_name(table) do
    lookup_live(table)
  catch
    :error, :badarg -> :undefined
  end

  @spec send(:ets.table(), term()) :: pid()
  def send(table, msg) do
    case whereis_name(table) do
      pid when is_pid(pid) ->
        Kernel.send(pid, msg)
        pid

      :undefined ->
        exit({:badarg, {table, msg}})
    end
  end

  defp lookup_live(table) do
    case :ets.lookup(table, @key) do
      [{@key, pid}] when is_pid(pid) ->
        if Process.alive?(pid), do: pid, else: :undefined

      _ ->
        :undefined
    end
  end
end
