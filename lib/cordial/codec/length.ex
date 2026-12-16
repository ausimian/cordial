defmodule Cordial.Codec.Length do
  @moduledoc """
  Production `Cordial.Codec` implementation for 4-byte big-endian
  length-prefixed Apple Property List frames (`lockdownd` and most Apple device
  services), wrapping `Cordial.Wire.LengthFrame`.

  `encode/1` serializes messages as XML plists; `decode/1` accepts both XML
  and binary (`bplist00`) plists via `Pealist`.
  """

  @behaviour Cordial.Codec

  alias Cordial.Error
  alias Cordial.Wire.LengthFrame

  @impl true
  @spec encode(term()) :: {:ok, binary()} | {:error, Error.t()}
  def encode(message) do
    LengthFrame.encode_plist(message)
  end

  @impl true
  @spec decode(term()) :: {:ok, term()} | {:error, Error.t()}
  def decode(frame) do
    LengthFrame.decode_plist(frame)
  end

  @impl true
  @spec decode(term(), non_neg_integer()) :: {:ok, term()} | {:error, Error.t()}
  def decode(frame, max_frame_size) do
    LengthFrame.decode_plist(frame, max_frame_size)
  end
end
