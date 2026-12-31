defmodule Cordial.WorkerTest do
  use ExUnit.Case, async: true

  import ExUnit.CaptureLog

  alias Cordial.{Error, Worker}

  defmodule FailingChild do
    use GenServer, restart: :temporary

    def start_link(reply), do: GenServer.start_link(__MODULE__, reply)

    @impl true
    def init(reply), do: reply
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
  end
end
