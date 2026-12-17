defmodule Cordial.Options do
  @moduledoc false

  # Internal Layer 3 option validation shared by the public API modules.
  # Malformed options are programming errors, so these raise `ArgumentError`
  # rather than returning `{:error, %Cordial.Error{}}`.

  # The message leaves out the options themselves, which may carry pair
  # record private keys or `:ssl` passwords.
  @doc false
  @spec keyword!(term()) :: keyword()
  def keyword!(opts) do
    if Keyword.keyword?(opts) do
      opts
    else
      raise ArgumentError, "expected a keyword list of options"
    end
  end

  @doc false
  @spec timeout!(term(), atom()) :: timeout()
  def timeout!(timeout, key \\ :timeout)
  def timeout!(:infinity, _key), do: :infinity
  def timeout!(timeout, _key) when is_integer(timeout) and timeout >= 0, do: timeout
  def timeout!(invalid, key), do: invalid!(key, invalid)

  @doc false
  @spec fetch_timeout!(term(), timeout()) :: timeout()
  def fetch_timeout!(opts, default) do
    opts
    |> keyword!()
    |> Keyword.get(:timeout, default)
    |> timeout!()
  end

  @doc false
  @spec invalid!(atom(), term()) :: no_return()
  def invalid!(key, value) do
    raise ArgumentError, "invalid #{inspect(key)} option: #{inspect(value)}"
  end
end
