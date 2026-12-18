defmodule Cordial.Server.Helpers do
  @moduledoc false

  # Internal Layer 2 helpers shared by the `Cordial.Server` modules. They
  # stay in plain recursive Elixir, without `Keyword`, so that Lynx can
  # translate them. `Cordial.Server.Monitor` uses only `get_opt/3`.

  alias Cordial.Error

  @doc false
  # Returns the value for `key` in the keyword list `opts`, or `default`.
  @spec get_opt(keyword(), atom(), term()) :: term()
  def get_opt([], _key, default), do: default
  def get_opt([{key, val} | _rest], key, _default), do: val
  def get_opt([_other | rest], key, default), do: get_opt(rest, key, default)

  @doc false
  # Arms `sock` for one message with `active: :once`.
  @spec arm_socket(module(), Cordial.Transport.socket()) :: :ok | {:error, Error.t()}
  def arm_socket(transport, sock) do
    case transport.setopts(sock, active: :once) do
      :ok -> :ok
      {:error, reason} -> {:error, transport_error(reason)}
    end
  end

  @doc false
  # Normalizes a transport failure `reason` into a `%Cordial.Error{}`. Unlike
  # `Cordial.Error.from_reason/1`, a bare `:timeout` stays a
  # `:transport_error`: `Cordial.Syslog.Stream` reads a `:timeout` reply from
  # the worker as its own call timing out.
  @spec transport_error(term()) :: Error.t()
  def transport_error(:closed), do: Error.new(:closed)
  def transport_error(%Error{} = err), do: err
  def transport_error(reason), do: Error.new(:transport_error, reason)
end
