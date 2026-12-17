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
  @spec new(non_neg_integer()) :: nil
  def new(_max_frame_size), do: nil

  @impl true
  @spec encode(term()) :: {:ok, {:tuple_frame, term()}}
  def encode(message) do
    {:ok, {:tuple_frame, message}}
  end

  @impl true
  @spec decode(nil, term()) :: {:ok, [term()], nil} | {:error, [], Error.t()}
  def decode(state, {:tuple_frame, message}) do
    {:ok, [message], state}
  end

  def decode(_state, _invalid) do
    {:error, [], Error.new(:invalid_frame, :invalid_tuple_frame)}
  end

  @impl true
  @spec buffered?(nil) :: false
  def buffered?(_state), do: false
end
