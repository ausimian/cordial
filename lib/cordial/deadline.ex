defmodule Cordial.Deadline do
  @moduledoc false

  # Internal Layer 3 helpers for millisecond timeouts and monotonic deadlines,
  # shared by the public API modules so an operation's `:timeout` budget can be
  # split across several sequential steps.

  alias Cordial.Error

  @type t :: :infinity | integer()

  @doc false
  @spec new(timeout()) :: t()
  def new(:infinity), do: :infinity
  def new(timeout), do: System.monotonic_time(:millisecond) + timeout

  @doc false
  @spec remaining(t()) :: timeout()
  def remaining(:infinity), do: :infinity
  def remaining(deadline), do: max(deadline - System.monotonic_time(:millisecond), 0)

  @doc false
  @spec validate_timeout(term(), atom()) :: {:ok, timeout()} | {:error, Error.t()}
  def validate_timeout(timeout, key \\ :timeout)
  def validate_timeout(:infinity, _key), do: {:ok, :infinity}

  def validate_timeout(timeout, _key) when is_integer(timeout) and timeout >= 0,
    do: {:ok, timeout}

  def validate_timeout(invalid, key), do: {:error, Error.new(:invalid_option, {key, invalid})}

  @doc false
  @spec fetch_timeout(term(), timeout()) :: {:ok, timeout()} | {:error, Error.t()}
  def fetch_timeout(opts, default) do
    if Keyword.keyword?(opts) do
      validate_timeout(Keyword.get(opts, :timeout, default))
    else
      {:error, Error.new(:invalid_option, opts)}
    end
  end
end
