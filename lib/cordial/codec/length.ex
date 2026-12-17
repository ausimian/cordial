defmodule Cordial.Codec.Length do
  @moduledoc """
  Production `Cordial.Codec` implementation for 4-byte big-endian
  length-prefixed Apple Property List frames (`lockdownd` and most Apple device
  services), wrapping `Cordial.Wire.LengthFrame`.

  `encode/1` serializes messages as XML plists; `decode/2` accepts both XML
  and binary (`bplist00`) plists via `Pealist`.
  """

  @behaviour Cordial.Codec

  alias Cordial.Error
  alias Cordial.Wire.{Buffer, LengthFrame}

  @impl true
  @spec new(non_neg_integer()) :: Buffer.t()
  def new(max_frame_size), do: Buffer.new(:length, max_frame_size)

  @impl true
  @spec encode(term()) :: {:ok, binary()} | {:error, Error.t()}
  def encode(message) do
    LengthFrame.encode_plist(message)
  end

  @impl true
  @spec decode(Buffer.t(), term()) :: {:ok, [term()], Buffer.t()} | {:error, [term()], Error.t()}
  def decode(%Buffer{} = buffer, chunk) do
    Buffer.feed_decoded(buffer, chunk, &LengthFrame.decode_raw_plist/1)
  end

  @impl true
  @spec buffered?(Buffer.t()) :: boolean()
  def buffered?(%Buffer{data: data}), do: data != <<>>
end
