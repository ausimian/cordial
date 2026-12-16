defmodule Cordial.Codec.Mux do
  @moduledoc """
  Production `Cordial.Codec` implementation for `usbmuxd` plist frames
  (16-byte little-endian header followed by a `Pealist`-encoded XML plist),
  wrapping `Cordial.Wire.MuxFrame`.

  Messages use the `t:Cordial.Wire.MuxFrame.plist_frame/0` shape
  `%{tag: non_neg_integer(), payload: term()}`.
  """

  @behaviour Cordial.Codec

  alias Cordial.Error
  alias Cordial.Wire.MuxFrame

  @max_u32 0xFFFF_FFFF

  @impl true
  @spec encode(term()) :: {:ok, binary()} | {:error, Error.t()}
  def encode(%{tag: tag, payload: payload} = message)
      when map_size(message) == 2 and is_integer(tag) and tag >= 0 and tag <= @max_u32 do
    MuxFrame.encode_plist(tag, payload)
  end

  def encode(%{tag: _tag, payload: _payload} = message) when map_size(message) == 2 do
    {:error, Error.new(:invalid_frame, :invalid_header)}
  end

  def encode(_invalid) do
    {:error, Error.new(:invalid_frame, :invalid_mux_message)}
  end

  @impl true
  @spec decode(term()) :: {:ok, MuxFrame.plist_frame()} | {:error, Error.t()}
  def decode(frame) do
    MuxFrame.decode_plist(frame)
  end

  @impl true
  @spec decode(term(), non_neg_integer()) :: {:ok, MuxFrame.plist_frame()} | {:error, Error.t()}
  def decode(frame, max_frame_size) do
    MuxFrame.decode_plist(frame, max_frame_size)
  end
end
