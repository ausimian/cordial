defmodule Cordial.Deadline do
  @moduledoc false

  # Internal Layer 3 helpers for millisecond timeouts and monotonic deadlines,
  # shared by the public API modules so an operation's `:timeout` budget can be
  # split across several sequential steps.

  @type t :: :infinity | integer()

  @doc false
  @spec new(timeout()) :: t()
  def new(:infinity), do: :infinity
  def new(timeout), do: now() + timeout

  @doc false
  @spec remaining(t()) :: timeout()
  def remaining(:infinity), do: :infinity
  def remaining(deadline), do: max(deadline - now(), 0)

  # Test-only clock override so deadline-expiry paths can be exercised
  # deterministically without sleeps. Reads are confined to the calling
  # process and fail open to the monotonic clock for any non-integer value.
  @doc false
  @spec put_now(integer()) :: :ok
  def put_now(now_ms) when is_integer(now_ms) do
    Process.put(__MODULE__, now_ms)
    :ok
  end

  @doc false
  @spec clear_now() :: :ok
  def clear_now do
    Process.delete(__MODULE__)
    :ok
  end

  defp now do
    case Process.get(__MODULE__) do
      now_ms when is_integer(now_ms) -> now_ms
      _other -> System.monotonic_time(:millisecond)
    end
  end
end
