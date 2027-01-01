defmodule Cordial.WorkerTest do
  use ExUnit.Case, async: true

  import ExUnit.CaptureLog

  alias Cordial.{Error, Worker}
  alias Cordial.Test.Sync

  defmodule FailingChild do
    use GenServer, restart: :temporary

    def start_link(reply), do: GenServer.start_link(__MODULE__, reply)

    @impl true
    def init(reply), do: reply
  end

  defmodule StallingWorker do
    use GenServer

    def start(test_pid), do: GenServer.start(__MODULE__, test_pid)

    @impl true
    def init(test_pid), do: {:ok, test_pid}

    @impl true
    def handle_call(:stall, _from, test_pid) do
      send(test_pid, {:in_call, self()})
      Process.sleep(:infinity)
    end

    @impl true
    def handle_info(:stall, test_pid) do
      send(test_pid, {:stalled, self()})
      Process.sleep(:infinity)
    end

    @impl true
    def terminate(_reason, test_pid) do
      send(test_pid, {:in_terminate, self()})
      Process.sleep(:infinity)
    end
  end

  defmodule ExitingWorker do
    use GenServer

    def start(test_pid), do: GenServer.start(__MODULE__, test_pid)

    @impl true
    def init(test_pid), do: {:ok, test_pid}

    @impl true
    def handle_info(:stall, test_pid) do
      send(test_pid, {:stalled, self()})

      receive do
        {:stop, reason} -> {:stop, reason, test_pid}
      end
    end
  end

  describe "start_child/2" do
    test "exits with :noproc without echoing child spec arguments when supervisor is not running" do
      missing = :"cordial_missing_sup_#{System.unique_integer([:positive])}"
      secret = "synthetic-worker-secret"

      reason = catch_exit(Worker.start_child(missing, {FailingChild, {:stop, secret}}))

      assert {:noproc, {DynamicSupervisor, :start_child, [^missing, :redacted]}} = reason
      refute inspect(reason) =~ secret
    end

    test "normalizes errors and redacts sensitive start failures" do
      sup = :"cordial_worker_sup_#{System.unique_integer([:positive])}"
      start_supervised!({DynamicSupervisor, name: sup, strategy: :one_for_one})
      secret = "synthetic-init-secret"

      err = Error.new(:invalid_state, :example)
      assert {:error, ^err} = Worker.start_child(sup, {FailingChild, {:stop, err}})

      assert {:error, %Error{reason: :transport_error, detail: :bad_atom}} =
               Worker.start_child(sup, {FailingChild, {:stop, :bad_atom}})

      assert {:error, %Error{reason: :transport_error, detail: :child_start_failed}} =
               Worker.start_child(sup, {FailingChild, {:stop, {:secret, secret}}})
    end

    test "redacts GenServer.call exits from a non-supervisor target" do
      not_a_sup = :"cordial_not_a_sup_#{System.unique_integer([:positive])}"
      {:ok, pid} = Agent.start(fn -> :ok end, name: not_a_sup)
      on_exit(fn -> if Process.alive?(pid), do: Agent.stop(pid) end)
      secret = "synthetic-call-secret"

      capture_log(fn ->
        assert {:error, %Error{reason: :transport_error, detail: :child_start_failed}} =
                 Worker.start_child(not_a_sup, {FailingChild, {:stop, secret}})
      end)
    end
  end

  describe "kill/1 and stop_or_kill/2" do
    test "kill/1 waits for the process to exit and is idempotent on dead pids" do
      test_pid = self()

      pid =
        spawn(fn ->
          Process.flag(:trap_exit, true)
          send(test_pid, {:ready, self()})
          Process.sleep(:infinity)
        end)

      assert_receive {:ready, ^pid}, 5_000
      assert :ok == Worker.kill(pid)
      assert {:noproc, _} = catch_exit(GenServer.stop(pid))
      refute Process.alive?(pid)
      assert :ok == Worker.kill(pid)
    end

    test "stop_or_kill/2 kills a stalled process after stop_fun times out and waits for exit" do
      test_pid = self()

      pid =
        spawn(fn ->
          Process.flag(:trap_exit, true)
          send(test_pid, {:ready, self()})
          Process.sleep(:infinity)
        end)

      assert_receive {:ready, ^pid}, 5_000
      assert :ok == Worker.stop_or_kill(pid, fn -> GenServer.stop(pid, :normal, 20) end)
      refute Process.alive?(pid)
    end

    test "stop_or_kill/2 returns :ok when a stalled worker is killed before terminate/2" do
      {:ok, pid} = StallingWorker.start(self())
      send(pid, :stall)
      assert_receive {:stalled, ^pid}, 5_000

      task =
        Task.async(fn ->
          Worker.stop_or_kill(pid, fn -> GenServer.stop(pid, :normal, 5_000) end)
        end)

      Sync.wait_until(fn ->
        case Process.info(pid, :messages) do
          {:messages, msgs} -> Enum.any?(msgs, &match?({:system, _, {:terminate, :normal}}, &1))
          nil -> false
        end
      end)

      Process.exit(pid, :kill)
      assert :ok == Task.await(task, 5_000)
      refute Process.alive?(pid)
    end

    test "stop_or_kill/2 returns :ok when a worker is killed inside terminate/2" do
      {:ok, pid} = StallingWorker.start(self())

      task =
        Task.async(fn ->
          Worker.stop_or_kill(pid, fn -> GenServer.stop(pid, :normal, 5_000) end)
        end)

      assert_receive {:in_terminate, ^pid}, 5_000
      Process.exit(pid, :kill)
      assert :ok == Task.await(task, 5_000)
      refute Process.alive?(pid)
    end

    test "stop/2 returns :ok when a stalled worker exits before acknowledging :sys.terminate" do
      for {exit_reason, stop_reason} <- [
            {:normal, :shutdown},
            {:shutdown, :normal},
            {{:shutdown, :closing}, :normal}
          ] do
        {:ok, pid} = ExitingWorker.start(self())
        send(pid, :stall)
        assert_receive {:stalled, ^pid}, 5_000

        task =
          Task.async(fn ->
            Worker.stop(pid, fn -> GenServer.stop(pid, stop_reason, 5_000) end)
          end)

        Sync.wait_until(fn ->
          case Process.info(pid, :messages) do
            {:messages, msgs} ->
              Enum.any?(msgs, &match?({:system, _, {:terminate, ^stop_reason}}, &1))

            nil ->
              false
          end
        end)

        send(pid, {:stop, exit_reason})
        assert :ok == Task.await(task, 5_000)
        refute Process.alive?(pid)
      end

      capture_log(fn ->
        {:ok, pid} = ExitingWorker.start(self())
        send(pid, :stall)
        assert_receive {:stalled, ^pid}, 5_000

        task =
          Task.async(fn ->
            Worker.stop(pid, fn -> GenServer.stop(pid, :normal, 5_000) end)
          end)

        Sync.wait_until(fn ->
          case Process.info(pid, :messages) do
            {:messages, msgs} ->
              Enum.any?(msgs, &match?({:system, _, {:terminate, :normal}}, &1))

            nil ->
              false
          end
        end)

        send(pid, {:stop, {:nodedown, :peer@host}})
        assert :ok == Task.await(task, 5_000)
        refute Process.alive?(pid)
      end)
    end

    test "stop_or_kill/2 re-raises unexpected exits" do
      pid = self()
      nested = {{:killed, {SomeMod, :other, []}}, {GenServer, :stop, [pid, :normal, 5_000]}}

      nested_shutdown =
        {{{:shutdown, :closing}, {GenServer, :call, [pid, :req, 5_000]}},
         {GenServer, :stop, [pid, :normal, 5_000]}}

      sys_term_boom =
        {{:boom, {:sys, :terminate, [pid, :normal, 5_000]}},
         {GenServer, :stop, [pid, :normal, 5_000]}}

      assert {:boom, {GenServer, :stop, _}} =
               catch_exit(
                 Worker.stop_or_kill(pid, fn ->
                   exit({:boom, {GenServer, :stop, [pid, :normal, 5_000]}})
                 end)
               )

      assert ^nested = catch_exit(Worker.stop_or_kill(pid, fn -> exit(nested) end))

      assert ^nested_shutdown =
               catch_exit(Worker.stop_or_kill(pid, fn -> exit(nested_shutdown) end))

      assert ^sys_term_boom =
               catch_exit(Worker.stop_or_kill(pid, fn -> exit(sys_term_boom) end))

      assert :killed = catch_exit(Worker.stop_or_kill(pid, fn -> exit(:killed) end))
    end
  end

  describe "call/2" do
    test "returns {:error, :closed} when the worker is killed during the call" do
      {:ok, pid} = StallingWorker.start(self())

      task =
        Task.async(fn ->
          Worker.call(fn -> GenServer.call(pid, :stall, 5_000) end)
        end)

      assert_receive {:in_call, ^pid}, 5_000
      Process.exit(pid, :kill)
      assert {:error, %Error{reason: :closed}} = Task.await(task, 5_000)
    end
  end
end
