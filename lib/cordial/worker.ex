defmodule Cordial.Worker do
  @moduledoc false

  # Internal Layer 3 helpers for calling, starting, and stopping the GenServer
  # workers behind the public API (`Cordial.Lockdown`, `Cordial.Syslog`, and
  # `Cordial.Monitor`), mapping exits from a process that is already gone into
  # `%Cordial.Error{}` results. Child startup also strips OTP call arguments
  # from errors because they may include sensitive configuration.

  alias Cordial.{Error, Options}

  # Pin the PID before making any calls. GenServer.whereis/1 leaves a
  # {name, remote_node} pair unresolved, but resolves local pairs and names.
  @doc false
  @spec local_pid(GenServer.server()) :: {:ok, pid()} | {:error, Error.t()}
  def local_pid(server) do
    case GenServer.whereis(server) do
      pid when is_pid(pid) and node(pid) == node() -> {:ok, pid}
      nil -> {:error, Error.new(:closed)}
      _remote -> {:error, Error.new(:invalid_target, :remote_server)}
    end
  end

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
  # Starts `spec` under the `DynamicSupervisor` `supervisor`, normalizing
  # failures into `%Cordial.Error{}`. A supervisor that is not running
  # returns `:supervisor_not_found`. A malformed `supervisor` reference is
  # misuse, so whatever the lookup raises (including from a `{:via, ...}`
  # module) propagates unchanged.
  @spec start_child(Supervisor.supervisor(), Supervisor.child_spec() | {module(), term()}) ::
          {:ok, pid()} | {:error, Error.t()}
  def start_child(supervisor, spec) do
    case local_pid(supervisor) do
      {:ok, pid} ->
        do_start_child(pid, spec, supervisor)

      {:error, %Error{reason: :closed}} ->
        {:error, Error.new(:supervisor_not_found, supervisor)}

      {:error, %Error{reason: :invalid_target}} ->
        {:error, Error.new(:invalid_target, :remote_supervisor)}
    end
  end

  defp do_start_child(pid, spec, supervisor) do
    case DynamicSupervisor.start_child(pid, spec) do
      {:ok, pid} -> {:ok, pid}
      {:ok, pid, _info} -> {:ok, pid}
      {:error, %Error{} = err} -> {:error, err}
      {:error, {:already_started, pid}} -> {:error, Error.new(:already_started, pid)}
      {:error, {:invalid_child_spec, _}} -> Options.invalid!(:supervisor)
      {:error, reason} when is_atom(reason) -> {:error, Error.new(:transport_error, reason)}
      {:error, _reason} -> {:error, Error.new(:transport_error, :child_start_failed)}
    end
  catch
    :exit, {:noproc, _} ->
      {:error, Error.new(:supervisor_not_found, supervisor)}

    :exit, {:timeout, _} ->
      {:error, Error.new(:timeout)}

    :exit, {{:nodedown, _}, _} ->
      {:error, Error.new(:closed)}

    :exit, {:calling_self, _} ->
      Options.invalid!(:supervisor)

    :exit, {_reason, {GenServer, :call, _args}} ->
      {:error, Error.new(:transport_error, :child_start_failed)}
  end

  @doc false
  # Brutally kills a stalled local worker `pid` if it is still alive.
  @spec kill(pid()) :: :ok
  def kill(pid) when is_pid(pid) do
    if Process.alive?(pid) do
      Process.exit(pid, :kill)
    end

    :ok
  end

  defp call_error({:timeout, _}, _shutdown_error?), do: {:ok, Error.new(:timeout)}
  defp call_error({{:shutdown, %Error{} = err}, _}, true), do: {:ok, err}

  defp call_error(reason, _shutdown_error?) do
    if gone?(reason), do: {:ok, Error.new(:closed)}, else: :error
  end

  defp gone?({:noproc, _}), do: true
  defp gone?({:normal, _}), do: true
  defp gone?({:shutdown, _}), do: true
  defp gone?({{:shutdown, _}, _}), do: true
  defp gone?({{:nodedown, _}, _}), do: true
  defp gone?(_reason), do: false

  # `{:global, name}` is also a two-atom tuple, but is not a `{name, node}`
  # reference and is reachable on standalone nodes.
  defp unreachable_remote?({:global, _name}), do: false

  defp unreachable_remote?({name, target_node})
       when is_atom(name) and is_atom(target_node) and target_node != node(),
       do: not Node.alive?()

  defp unreachable_remote?(_server), do: false
end
