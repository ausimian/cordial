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

  # `server!/2` and `name!/2` check only the shape of `GenServer.server()`
  # and `GenServer.name()`, so a malformed option raises before any I/O. A
  # server, or a `{:via, mod, term}` module, may not be `nil` or a boolean.
  # Whether the server is running, or the name is free, is left to
  # `GenServer` and `DynamicSupervisor`.
  @doc false
  @spec server!(term(), atom()) :: GenServer.server()
  def server!(pid, _key) when is_pid(pid), do: pid

  def server!(invalid, key) when is_nil(invalid) or is_boolean(invalid),
    do: invalid!(key, invalid)

  def server!({name, node} = server, _key) when is_atom(name) and is_atom(node), do: server
  def server!(server, key), do: name!(server, key)

  @doc false
  @spec name!(term(), atom()) :: GenServer.name() | nil
  def name!(name, _key) when is_atom(name), do: name
  def name!({:global, _term} = name, _key), do: name

  def name!({:via, mod, _term} = name, _key)
      when is_atom(mod) and not is_nil(mod) and not is_boolean(mod),
      do: name

  def name!(invalid, key), do: invalid!(key, invalid)

  @doc false
  @spec invalid!(atom(), term()) :: no_return()
  def invalid!(key, value) do
    raise ArgumentError, "invalid #{inspect(key)} option: #{inspect(value)}"
  end
end
