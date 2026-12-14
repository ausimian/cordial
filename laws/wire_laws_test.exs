defmodule Cordial.WireLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Cordial.Wire.{LengthFrame, MuxFrame}

  laws "MuxFrame.swap16" do
    postlude "postlude/swap16"

    law swap16_bounds(p),
      requires: is_integer(p) and p >= 0 and p <= 65_535,
      ensures:
        (
          s = MuxFrame.swap16(p)
          is_integer(s) and s >= 0 and s <= 65_535
        ),
      proof: ~LEAN"""
      exact Swap16Proofs.swap16_bounds p requires
      """

    law swap16_involution(p),
      requires: is_integer(p) and p >= 0 and p <= 65_535,
      ensures: MuxFrame.swap16(MuxFrame.swap16(p)) === p,
      proof: ~LEAN"""
      exact Swap16Proofs.swap16_involution p requires
      """
  end

  laws "LengthFrame" do
    postlude "postlude/length_frame"

    law length_frame_roundtrip(payload),
      requires: is_binary(payload) and byte_size(payload) <= 16_777_216,
      ensures:
        (case LengthFrame.encode_raw(payload) do
           {:ok, bin} -> LengthFrame.decode_raw(bin) === {:ok, payload}
           _ -> false
         end),
      proof: ~LEAN"""
      exact LengthFrameProofs.length_frame_roundtrip payload requires
      """
  end
end
