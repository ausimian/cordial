defmodule Cordial.Test.Sync do
  @moduledoc false

  import ExUnit.Assertions

  @default_timeout 5_000

  @doc """
  Monitors `pid` and waits until `pid` has processed the monitor signal.

  Use this before signalling a different process that causes `pid` to exit, so
  the resulting `:DOWN` message carries `pid`'s actual exit reason rather than
  `:noproc`. Fails if `pid` exits before registration is confirmed.
  """
  @spec monitor_registered(pid()) :: reference()
  def monitor_registered(pid) when is_pid(pid) do
    ref = Process.monitor(pid)

    case Process.info(pid, :monitored_by) do
      {:monitored_by, pids} ->
        assert self() in pids
        ref

      nil ->
        Process.demonitor(ref, [:flush])
        flunk("expected #{inspect(pid)} to stay alive until monitor registration was confirmed")
    end
  end

  def wait_until(pred, timeout_ms \\ @default_timeout) when is_function(pred, 0) do
    deadline = System.monotonic_time(:millisecond) + timeout_ms
    do_wait_until(pred, deadline)
  end

  def assert_no_children(sup, timeout_ms \\ @default_timeout) do
    deadline = System.monotonic_time(:millisecond) + timeout_ms
    do_assert_no_children(sup, deadline)
  end

  # Tests run concurrently against Cordial's shared internal supervisor, so
  # these helpers pick out a test's own syslog workers by their tag. A worker
  # too busy to report its state is counted, even if another test owns it, so
  # check for a live worker with `in`, not an exact list.

  @doc """
  Returns the `Cordial.Server.Syslog` workers under `Cordial.Syslog.Supervisor`
  that deliver with `tag`, counting any live worker too busy to report its
  state.
  """
  def syslog_workers(tag) do
    workers(Cordial.Syslog.Supervisor, &match?(%{tag: ^tag}, &1))
  end

  @doc "Waits until `syslog_workers(tag)` is empty."
  def assert_no_syslog_workers(tag, timeout_ms \\ @default_timeout) do
    assert_none(fn -> syslog_workers(tag) end, "Syslog worker for #{inspect(tag)}", timeout_ms)
  end

  defp assert_none(fun, label, timeout_ms) do
    wait_until(fn -> fun.() == [] end, timeout_ms)
  rescue
    e in ExUnit.AssertionError ->
      reraise %{e | message: "expected no #{label}, got #{inspect(fun.())}"}, __STACKTRACE__
  end

  defp workers(sup, match?) do
    for {_id, pid, _type, _mods} <- DynamicSupervisor.which_children(sup),
        is_pid(pid),
        worker_matches?(pid, match?),
        do: pid
  end

  # A worker that does not answer may be the stalled one a test is looking
  # for, so only a dead worker is ruled out.
  defp worker_matches?(pid, match?) do
    match?.(:sys.get_state(pid, 100))
  catch
    :exit, _ -> Process.alive?(pid)
  end

  def temp_socket_path(prefix) when is_binary(prefix) do
    Path.join(
      "/tmp",
      "#{prefix}_#{System.pid()}_#{System.unique_integer([:positive])}.sock"
    )
  end

  defp do_wait_until(pred, deadline) do
    if pred.() do
      :ok
    else
      if System.monotonic_time(:millisecond) < deadline do
        Process.sleep(5)
        do_wait_until(pred, deadline)
      else
        assert pred.()
      end
    end
  end

  defp do_assert_no_children(sup, deadline) do
    case DynamicSupervisor.which_children(sup) do
      [] ->
        assert DynamicSupervisor.count_children(sup).active == 0
        :ok

      children ->
        if System.monotonic_time(:millisecond) < deadline do
          Process.sleep(5)
          do_assert_no_children(sup, deadline)
        else
          assert children == []
        end
    end
  end
end
