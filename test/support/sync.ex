defmodule Cordial.Test.Sync do
  @moduledoc false

  import ExUnit.Assertions

  @default_timeout 5_000

  def wait_until(pred, timeout_ms \\ @default_timeout) when is_function(pred, 0) do
    deadline = System.monotonic_time(:millisecond) + timeout_ms
    do_wait_until(pred, deadline)
  end

  def assert_no_children(sup, timeout_ms \\ @default_timeout) do
    deadline = System.monotonic_time(:millisecond) + timeout_ms
    do_assert_no_children(sup, deadline)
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
