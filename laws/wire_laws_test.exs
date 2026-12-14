defmodule Cordial.WireLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Cordial.Wire.{Buffer, LengthFrame, MuxFrame, NullFrame}

  @doc false
  def nul_free?(<<>>), do: true
  def nul_free?(<<0, _rest::binary>>), do: false
  def nul_free?(<<_byte, rest::binary>>), do: nul_free?(rest)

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

  laws "MuxFrame" do
    postlude "postlude/mux_frame"

    law mux_frame_raw_roundtrip(version, message, tag, payload),
      requires:
        is_integer(version) and version >= 0 and version <= 0xFFFF_FFFF and
          is_integer(message) and message >= 0 and message <= 0xFFFF_FFFF and
          is_integer(tag) and tag >= 0 and tag <= 0xFFFF_FFFF and
          is_binary(payload) and byte_size(payload) <= 16_777_200,
      ensures:
        (case MuxFrame.encode_raw(version, message, tag, payload) do
           {:ok, bin} -> MuxFrame.decode_raw(bin) === {:ok, {version, message, tag, payload}}
           _ -> false
         end),
      proof: ~LEAN"""
      exact MuxFrameProofs.mux_frame_raw_roundtrip version message tag payload requires
      """
  end

  laws "MuxFrame.plist" do
    postlude "postlude/mux_plist"
    cutoff &Kernel.struct!/2
    cutoff &Kernel.inspect/1
    cutoff &IO.warn_once/3
    cutoff ArgumentError
    cutoff_impls Enumerable, except: [List, Map]
    cutoff_impls String.Chars, except: [Integer, BitString]
    cutoff Pealist.Encoder.DateTime
    cutoff Pealist.Binary.Decode
    cutoff Pealist.Internal.Iso8601
    cutoff Pealist.Internal.Base64
    cutoff &Pealist.Xml.Decode.parse_xml_int/2
    cutoff &Pealist.Xml.Decode.parse_xml_real/2
    cutoff &Integer.parse/2
    cutoff &:lists.seq/2
    cutoff &:lists.seq/3
    termination_suffix &Pealist.Xml.Lexer.skip_doctype/5, ~LEAN"partial_fixpoint"
    termination_suffix &Pealist.Xml.Lexer.skip_ws/3, ~LEAN"partial_fixpoint"
    termination_suffix &Pealist.Xml.Lexer.scan_plain/3, ~LEAN"partial_fixpoint"
    termination_suffix &Pealist.Xml.Lexer.scan_name/3, ~LEAN"partial_fixpoint"
    termination_suffix &Pealist.Xml.Lexer.read_tag_rest/5, ~LEAN"partial_fixpoint"
    termination_suffix &Pealist.Xml.Lexer.find_semi/4, ~LEAN"partial_fixpoint"
    termination_suffix &Pealist.Xml.Lexer.read_text_slow/5, ~LEAN"partial_fixpoint"
    termination_suffix &Pealist.Xml.Lexer.read_text/4, ~LEAN"partial_fixpoint"
    termination_suffix &Pealist.Xml.Lexer.lex/4, ~LEAN"partial_fixpoint", recur: true

    law mux_frame_plist_roundtrip(tag, payload),
      requires:
        is_integer(tag) and tag >= 0 and tag <= 0xFFFF_FFFF and
          (case Pealist.encode_xml(payload, %Pealist.EncodeOptions{}) do
             {:ok, xml} ->
               is_binary(xml) and byte_size(xml) <= 16_777_200 and
                 Pealist.decode(xml, %Pealist.DecodeOptions{}) === {:ok, payload}

             _ ->
               false
           end),
      ensures:
        (case MuxFrame.encode_plist(tag, payload) do
           {:ok, bin} -> MuxFrame.decode_plist(bin) === {:ok, %{tag: tag, payload: payload}}
           _ -> false
         end),
      proof: ~LEAN"""
      exact MuxPlistProofs.mux_frame_plist_roundtrip tag payload requires
      """

    law mux_frame_plist_rejects_bad_header(version, message, tag, payload),
      requires:
        is_integer(version) and version >= 0 and version <= 0xFFFF_FFFF and
          is_integer(message) and message >= 0 and message <= 0xFFFF_FFFF and
          is_integer(tag) and tag >= 0 and tag <= 0xFFFF_FFFF and
          is_binary(payload) and byte_size(payload) <= 16_777_200 and
          (version != 1 or message != 8),
      ensures:
        (case MuxFrame.encode_raw(version, message, tag, payload) do
           {:ok, bin} ->
             MuxFrame.decode_plist(bin) ===
               {:error,
                Cordial.Error.new(:invalid_frame, {:unexpected_mux_header, version, message})}

           _ ->
             false
         end),
      proof: ~LEAN"""
      exact MuxPlistProofs.mux_frame_plist_rejects_bad_header version message tag payload requires
      """
  end

  laws "NullFrame" do
    postlude "postlude/null_frame"

    law null_frame_roundtrip(payload, max_size, trailing),
      requires:
        is_binary(payload) and is_binary(trailing) and
          is_integer(max_size) and max_size >= 0 and
          byte_size(payload) <= max_size and
          Cordial.WireLawsTest.nul_free?(payload),
      ensures:
        (case NullFrame.encode_raw(payload, max_size) do
           {:ok, bin} ->
             NullFrame.take_raw(<<bin::binary, trailing::binary>>, max_size) ===
               {:ok, payload, trailing}

           _ ->
             false
         end),
      proof: ~LEAN"""
      exact NullFrameProofs.null_frame_roundtrip payload max_size trailing requires
      """
  end

  laws "Buffer" do
    postlude "postlude/buffer"
    termination_suffix &Cordial.Wire.Buffer.drain/4, ~LEAN"partial_fixpoint"

    law buffer_feed_total(format, initial, max_size, chunk),
      requires:
        format in [:mux, :length, :null] and
          is_binary(initial) and is_binary(chunk) and
          is_integer(max_size) and max_size >= 0,
      ensures:
        (
          buf = %Buffer{format: format, data: initial, max_frame_size: max_size}

          case Buffer.feed(buf, chunk) do
            {:ok, frames, %Buffer{format: ^format, data: rest, max_frame_size: ^max_size}} ->
              is_list(frames) and is_binary(rest)

            {:error, %Cordial.Error{reason: :invalid_frame}} ->
              true

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact BufferProofs.buffer_feed_total format initial max_size chunk requires
      """

    law buffer_fragmentation_invariance(format, initial, max_size, a, b),
      requires:
        format in [:mux, :length, :null] and
          is_binary(initial) and is_binary(a) and is_binary(b) and
          is_integer(max_size) and max_size >= 0,
      ensures:
        (
          buf = %Buffer{format: format, data: initial, max_frame_size: max_size}
          combined = Buffer.feed(buf, <<a::binary, b::binary>>)

          chunked =
            case Buffer.feed(buf, a) do
              {:ok, frames1, buf1} ->
                case Buffer.feed(buf1, b) do
                  {:ok, frames2, buf2} -> {:ok, frames1 ++ frames2, buf2}
                  {:error, _} = err -> err
                end

              {:error, _} = err ->
                err
            end

          combined === chunked
        ),
      proof: ~LEAN"""
      exact BufferProofs.buffer_fragmentation_invariance format initial max_size a b requires
      """
  end
end
