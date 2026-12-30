defmodule Cordial.Server.RequestTimer do
  @moduledoc false

  # The caller and worker share a local monotonic clock. Keep the absolute
  # timer alive until the request completes, including during TLS upgrade.
  def deadline(timeout), do: {:deadline, System.monotonic_time(:millisecond) + timeout}

  def arm({pid, _}, {:deadline, _}) when node(pid) != node(),
    do: {:error, Cordial.Error.new(:invalid_target, :remote_server)}

  def arm(from, {:deadline, at}) do
    if at <= System.monotonic_time(:millisecond) do
      {:error, Cordial.Error.new(:timeout)}
    else
      {:ok, Process.send_after(self(), {:request_timeout, from}, at, abs: true)}
    end
  end

  # Relative timeouts on direct GenServer requests start at receipt.
  def arm(from, timeout), do: arm(from, deadline(timeout))

  def remaining(timers, {from, _}) do
    case List.keyfind(timers, from, 0) do
      nil -> :infinity
      {_, ref} -> Process.read_timer(ref) || 0
    end
  end
end
