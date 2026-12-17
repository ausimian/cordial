defmodule Cordial.Deadline do
  @moduledoc false

  # Internal Layer 3 helpers for millisecond timeouts and monotonic deadlines,
  # shared by the public API modules so an operation's `:timeout` budget can be
  # split across several sequential steps.

  @type t :: :infinity | integer()

  @doc false
  @spec new(timeout()) :: t()
  def new(:infinity), do: :infinity
  def new(timeout), do: System.monotonic_time(:millisecond) + timeout

  @doc false
  @spec remaining(t()) :: timeout()
  def remaining(:infinity), do: :infinity
  def remaining(deadline), do: max(deadline - System.monotonic_time(:millisecond), 0)
end
