defmodule Cordial.Test.TupleCodec do
  @moduledoc """
  Lightweight `Cordial.Codec` implementation for ExUnit tests and Lynx
  `server_law` verification.

  Wraps protocol messages directly in tagged tuples (`{:tuple_frame, message}`)
  to avoid XML/binary plist encoding overhead during exhaustive interleaving
  search, while staying distinct from state-machine `{:frame, msg}` events.
  """

  @behaviour Cordial.Codec

  alias Cordial.Error

  @impl true
  @spec encode(term()) :: {:ok, {:tuple_frame, term()}}
  def encode(message) do
    {:ok, {:tuple_frame, message}}
  end

  @impl true
  @spec decode(term()) :: {:ok, term()} | {:error, Error.t()}
  def decode({:tuple_frame, message}) do
    {:ok, message}
  end

  def decode(_invalid) do
    {:error, Error.new(:invalid_frame, :invalid_tuple_frame)}
  end
end
