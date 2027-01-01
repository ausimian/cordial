defmodule Cordial.Worker do
  @moduledoc false

  # Internal Layer 3 helpers for calling, starting, and stopping the GenServer
  # workers behind the public API (`Cordial.Syslog` and `Cordial.Monitor`),
  # mapping exits from a process that is already gone into
  # `%Cordial.Error{}` results. Child startup also strips OTP call arguments
  # from errors because they may include sensitive configuration.

  alias Cordial.Error

  @doc false
  # Runs `fun` (typically a `GenServer.call/3`), returning its result.
  #
  # A call timeout becomes `{:error, %Error{reason: :timeout}}` and an exit
  # from a process that is gone becomes `{:error, %Error{reason: :closed}}`.
  # With `shutdown_error?: true`, a `{:shutdown, %Cordial.Error{}}` exit reason
  # is returned as that error instead of `:closed`.
  @spec call((-> result), keyword()) :: result | {:error, Error.t()} when result: term()
  def call(fun, opts \\ []) do
    fun.()
  catch
    :exit, reason ->
      case call_error(reason, Keyword.get(opts, :shutdown_error?, false)) do
        {:ok, err} -> {:error, err}
        :error -> :erlang.raise(:exit, reason, __STACKTRACE__)
      end
  end

  @doc false
  # Runs `fun` (typically `GenServer.stop/3`), returning `:ok` if it exits
  # because the target process is already gone.
  @spec ignore_gone((-> result)) :: result | :ok when result: term()
  def ignore_gone(fun) do
    fun.()
  catch
    :exit, reason ->
      if gone?(reason), do: :ok, else: :erlang.raise(:exit, reason, __STACKTRACE__)
  end

  @doc false
  # Stops `server` by running `stop_fun`, idempotently. A `{name, node}`
  # registered on another node is skipped when this node is not distributed,
  # since it cannot be reached.
  @spec stop(GenServer.server(), (-> term())) :: :ok
  def stop(server, stop_fun) do
    if unreachable_remote?(server) do
      :ok
    else
      _ = ignore_gone(stop_fun)
      :ok
    end
  end

  @doc false
  # Like `stop/2`, but brutally kills the local worker `pid` if `stop_fun`
  # times out, so cleanup paths always return `:ok`.
  @spec stop_or_kill(pid(), (-> term())) :: :ok
  def stop_or_kill(pid, stop_fun) when is_pid(pid) do
    stop(pid, stop_fun)
  catch
    :exit, {:timeout, _} -> kill(pid)
  end

  @doc false
  # Starts `spec` under one of Cordial's own `DynamicSupervisor`s, normalizing
  # start failures into `%Cordial.Error{}` without echoing child spec
  # arguments. If `:cordial` is not running, the `:noproc` exit propagates
  # without child spec arguments.
  @spec start_child(atom(), Supervisor.child_spec() | {module(), term()}) ::
          {:ok, pid()} | {:error, Error.t()}
  def start_child(supervisor, spec) when is_atom(supervisor) do
    case DynamicSupervisor.start_child(supervisor, spec) do
      {:ok, pid} -> {:ok, pid}
      {:ok, pid, _info} -> {:ok, pid}
      {:error, %Error{} = err} -> {:error, err}
      {:error, {:already_started, pid}} -> {:error, Error.new(:already_started, pid)}
      {:error, reason} when is_atom(reason) -> {:error, Error.new(:transport_error, reason)}
      {:error, _reason} -> {:error, Error.new(:transport_error, :child_start_failed)}
    end
  catch
    :exit, {:noproc, _} ->
      :erlang.raise(
        :exit,
        {:noproc, {DynamicSupervisor, :start_child, [supervisor, :redacted]}},
        __STACKTRACE__
      )

    :exit, {_reason, {GenServer, :call, _args}} ->
      {:error, Error.new(:transport_error, :child_start_failed)}
  end

  @doc false
  # Brutally kills a stalled local worker `pid` and waits for it to exit so
  # cleanup callers can safely flush mailbox messages without racing the kill.
  @spec kill(pid()) :: :ok
  def kill(pid) when is_pid(pid) do
    ref = Process.monitor(pid)
    Process.exit(pid, :kill)

    receive do
      {:DOWN, ^ref, :process, ^pid, _reason} -> :ok
    end
  end

  defp call_error({:timeout, _}, _shutdown_error?), do: {:ok, Error.new(:timeout)}
  defp call_error({{:shutdown, %Error{} = err}, _}, true), do: {:ok, err}

  defp call_error(reason, _shutdown_error?) do
    if gone?(reason), do: {:ok, Error.new(:closed)}, else: :error
  end

  defp gone?({{reason, {:sys, :terminate, _}}, _}), do: gone_reason?(reason)
  defp gone?({reason, _}), do: gone_reason?(reason)
  defp gone?(_reason), do: false

  defp gone_reason?(:noproc), do: true
  defp gone_reason?(:normal), do: true
  defp gone_reason?(:shutdown), do: true
  defp gone_reason?({:shutdown, _}), do: true
  defp gone_reason?({:nodedown, _}), do: true
  defp gone_reason?(:killed), do: true
  defp gone_reason?(_reason), do: false

  # `{:global, name}` is also a two-atom tuple, but is not a `{name, node}`
  # reference and is reachable on standalone nodes.
  defp unreachable_remote?({:global, _name}), do: false

  defp unreachable_remote?({name, target_node})
       when is_atom(name) and is_atom(target_node) and target_node != node(),
       do: not Node.alive?()

  defp unreachable_remote?(_server), do: false
end
