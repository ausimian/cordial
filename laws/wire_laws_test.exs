defmodule Cordial.WireLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Cordial.Wire.{AFCFrame, Buffer, LengthFrame, MuxFrame, NullFrame}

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

  @tag timeout: 300_000
  laws "LengthFrame.plist", options: [maxHeartbeats: 1_000_000] do
    postlude "postlude/length_plist"
    termination_suffix &Pealist.Internal.Utf16.decode_be_bytes/1, ~LEAN"partial_fixpoint"
    termination_suffix &Pealist.Binary.Decode.decode_object/5, ~LEAN"partial_fixpoint"
    termination_suffix &Pealist.Binary.Decode.decode_by_marker/5, ~LEAN"partial_fixpoint"
    termination_suffix &Pealist.Binary.Decode.decode_dict_pairs/6, ~LEAN"partial_fixpoint"
    termination_suffix &Pealist.Binary.Decode.decode_ref_list/6, ~LEAN"partial_fixpoint"
    termination_suffix &Pealist.Xml.Decode.parse_value/5, ~LEAN"partial_fixpoint"
    termination_suffix &Pealist.Xml.Decode.parse_open/8, ~LEAN"partial_fixpoint"
    termination_suffix &Pealist.Xml.Decode.parse_dict_entries/6, ~LEAN"partial_fixpoint"
    termination_suffix &Pealist.Xml.Decode.parse_array_items/6, ~LEAN"partial_fixpoint"

    law length_frame_plist_roundtrip(format, payload),
      requires:
        format in [:xml, :binary] and
          (case Pealist.encode(format, payload) do
             {:ok, bytes} ->
               is_binary(bytes) and byte_size(bytes) <= 16_777_216 and
                 Pealist.decode(bytes) === {:ok, payload}

             _ ->
               false
           end),
      ensures:
        (case LengthFrame.encode_plist(payload, format) do
           {:ok, bin} -> LengthFrame.decode_plist(bin) === {:ok, payload}
           _ -> false
         end),
      proof: ~LEAN"""
      exact LengthPlistProofs.length_frame_plist_roundtrip format payload requires
      """

    law length_frame_plist_default_roundtrip(payload),
      requires:
        (case Pealist.encode(:xml, payload) do
           {:ok, bytes} ->
             is_binary(bytes) and byte_size(bytes) <= 16_777_216 and
               Pealist.decode(bytes) === {:ok, payload}

           _ ->
             false
         end),
      ensures:
        (case LengthFrame.encode_plist(payload) do
           {:ok, bin} -> LengthFrame.decode_plist(bin) === {:ok, payload}
           _ -> false
         end),
      proof: ~LEAN"""
      exact LengthPlistProofs.length_frame_plist_default_roundtrip payload requires
      """

    law length_frame_plist_query_type_roundtrip(format),
      requires: format in [:xml, :binary],
      ensures:
        (
          payload = %{"Request" => "QueryType"}

          case LengthFrame.encode_plist(payload, format) do
            {:ok, bin} -> LengthFrame.decode_plist(bin) === {:ok, payload}
            _ -> false
          end
        ),
      proof: ~LEAN"""
      exact LengthPlistProofs.length_frame_plist_query_type_roundtrip format requires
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

    law mux_frame_raw_rejects_oversized(version, message, tag, payload, max_frame_size),
      requires:
        is_integer(version) and version >= 0 and version <= 0xFFFF_FFFF and
          is_integer(message) and message >= 0 and message <= 0xFFFF_FFFF and
          is_integer(tag) and tag >= 0 and tag <= 0xFFFF_FFFF and
          is_binary(payload) and
          is_integer(max_frame_size) and max_frame_size >= 16 and
          16 + byte_size(payload) > max_frame_size,
      ensures:
        MuxFrame.encode_raw(version, message, tag, payload, max_frame_size) ===
          {:error, Cordial.Error.new(:invalid_frame, :frame_too_large)},
      proof: ~LEAN"""
      exact MuxFrameProofs.mux_frame_raw_rejects_oversized version message tag payload max_frame_size requires
      """
  end

  @tag timeout: 300_000
  laws "MuxFrame.plist", options: [maxHeartbeats: 1_000_000] do
    postlude "postlude/mux_plist"
    cutoff Pealist.Binary.Decode
    termination_suffix &Pealist.Xml.Decode.parse_value/5, ~LEAN"partial_fixpoint"
    termination_suffix &Pealist.Xml.Decode.parse_open/8, ~LEAN"partial_fixpoint"
    termination_suffix &Pealist.Xml.Decode.parse_dict_entries/6, ~LEAN"partial_fixpoint"
    termination_suffix &Pealist.Xml.Decode.parse_array_items/6, ~LEAN"partial_fixpoint"

    law mux_frame_plist_roundtrip(tag, payload),
      requires:
        is_integer(tag) and tag >= 0 and tag <= 0xFFFF_FFFF and
          (case Pealist.encode_xml(payload) do
             {:ok, xml} ->
               is_binary(xml) and byte_size(xml) <= 16_777_200 and
                 Pealist.decode(xml) === {:ok, payload}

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

    law mux_frame_plist_result_roundtrip(tag),
      requires: is_integer(tag) and tag >= 0 and tag <= 0xFFFF_FFFF,
      ensures:
        (
          payload = %{"MessageType" => "Result", "Number" => 0}

          case MuxFrame.encode_plist(tag, payload) do
            {:ok, bin} -> MuxFrame.decode_plist(bin) === {:ok, %{tag: tag, payload: payload}}
            _ -> false
          end
        ),
      proof: ~LEAN"""
      exact MuxPlistProofs.mux_frame_plist_result_roundtrip tag requires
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

  laws "AFCFrame" do
    postlude "postlude/afc_frame"

    law afc_frame_raw_roundtrip(operation, packet_num, header_payload, data_payload),
      requires:
        is_integer(operation) and operation >= 0 and operation <= 0xFFFF_FFFF_FFFF_FFFF and
          is_integer(packet_num) and packet_num >= 0 and packet_num <= 0xFFFF_FFFF_FFFF_FFFF and
          is_binary(header_payload) and is_binary(data_payload) and
          40 + byte_size(header_payload) + byte_size(data_payload) <= 16_777_216 and
          (operation !== 2 or header_payload === <<>>),
      ensures:
        (case AFCFrame.encode_raw(operation, packet_num, header_payload, data_payload) do
           {:ok, bin} ->
             AFCFrame.decode_raw(bin) ===
               {:ok,
                %AFCFrame{
                  operation: operation,
                  packet_num: packet_num,
                  header_payload: header_payload,
                  data_payload: data_payload
                }}

           _ ->
             false
         end),
      proof: ~LEAN"""
      exact AFCFrameProofs.afc_frame_raw_roundtrip operation packet_num header_payload data_payload requires
      """

    law afc_frame_rejects_oversized(
          operation,
          packet_num,
          header_payload,
          data_payload,
          max_frame_size
        ),
        requires:
          is_integer(operation) and operation >= 0 and operation <= 0xFFFF_FFFF_FFFF_FFFF and
            is_integer(packet_num) and packet_num >= 0 and packet_num <= 0xFFFF_FFFF_FFFF_FFFF and
            is_binary(header_payload) and is_binary(data_payload) and
            is_integer(max_frame_size) and max_frame_size >= 40 and
            40 + byte_size(header_payload) + byte_size(data_payload) > max_frame_size,
        ensures:
          AFCFrame.encode_raw(
            operation,
            packet_num,
            header_payload,
            data_payload,
            max_frame_size
          ) ===
            {:error, Cordial.Error.new(:invalid_frame, :frame_too_large)},
        proof: ~LEAN"""
        exact AFCFrameProofs.afc_frame_rejects_oversized operation packet_num header_payload data_payload max_frame_size requires
        """

    law afc_frame_rejects_bad_magic(magic, rest, max_frame_size),
      requires:
        is_binary(magic) and byte_size(magic) === 8 and magic !== "CFA6LPAA" and
          is_binary(rest) and byte_size(rest) === 32 and
          is_integer(max_frame_size) and max_frame_size >= 40,
      ensures:
        AFCFrame.decode_header(<<magic::binary, rest::binary>>, max_frame_size) ===
          {:error, Cordial.Error.new(:invalid_frame, :invalid_magic)},
      proof: ~LEAN"""
      exact AFCFrameProofs.afc_frame_rejects_bad_magic magic rest max_frame_size requires
      """

    law afc_frame_rejects_invalid_lengths(
          entire_length,
          this_length,
          packet_num,
          operation,
          max_frame_size
        ),
        requires:
          is_integer(entire_length) and entire_length >= 0 and
            entire_length <= 0xFFFF_FFFF_FFFF_FFFF and
            is_integer(this_length) and this_length >= 0 and
            this_length <= 0xFFFF_FFFF_FFFF_FFFF and
            is_integer(packet_num) and packet_num >= 0 and
            packet_num <= 0xFFFF_FFFF_FFFF_FFFF and
            is_integer(operation) and operation >= 0 and
            operation <= 0xFFFF_FFFF_FFFF_FFFF and
            is_integer(max_frame_size) and max_frame_size >= 40 and
            (this_length < 40 or entire_length < this_length or entire_length > max_frame_size),
        ensures:
          (
            header =
              <<"CFA6LPAA", entire_length::unsigned-little-64, this_length::unsigned-little-64,
                packet_num::unsigned-little-64, operation::unsigned-little-64>>

            expected =
              cond do
                this_length < 40 -> :this_length_too_small
                entire_length < this_length -> :entire_length_too_small
                true -> :frame_too_large
              end

            AFCFrame.decode_header(header, max_frame_size) ===
              {:error, Cordial.Error.new(:invalid_frame, expected)}
          ),
        proof: ~LEAN"""
        exact AFCFrameProofs.afc_frame_rejects_invalid_lengths entire_length this_length packet_num operation max_frame_size requires
        """

    law afc_frame_rejects_data_header_payload(
          entire_length,
          this_length,
          packet_num,
          max_frame_size
        ),
        requires:
          is_integer(entire_length) and entire_length >= 0 and
            entire_length <= 0xFFFF_FFFF_FFFF_FFFF and
            is_integer(this_length) and this_length > 40 and
            this_length <= entire_length and
            is_integer(packet_num) and packet_num >= 0 and
            packet_num <= 0xFFFF_FFFF_FFFF_FFFF and
            is_integer(max_frame_size) and max_frame_size >= entire_length,
        ensures:
          (
            header =
              <<"CFA6LPAA", entire_length::unsigned-little-64, this_length::unsigned-little-64,
                packet_num::unsigned-little-64, 2::unsigned-little-64>>

            AFCFrame.decode_header(header, max_frame_size) ===
              {:error, Cordial.Error.new(:invalid_frame, :unexpected_header_payload)}
          ),
        proof: ~LEAN"""
        exact AFCFrameProofs.afc_frame_rejects_data_header_payload entire_length this_length packet_num max_frame_size requires
        """
  end

  laws "Buffer" do
    postlude "postlude/buffer"
    termination_suffix &Cordial.Wire.Buffer.drain/4, ~LEAN"partial_fixpoint"

    law buffer_feed_total(format, initial, max_size, chunk),
      requires:
        format in [:mux, :length, :null, :afc] and
          is_binary(initial) and is_binary(chunk) and
          is_integer(max_size) and max_size >= 0,
      ensures:
        (
          buf = %Buffer{format: format, data: initial, max_frame_size: max_size}

          case Buffer.feed(buf, chunk) do
            {:ok, frames, %Buffer{format: ^format, data: rest, max_frame_size: ^max_size}} ->
              is_list(frames) and is_binary(rest)

            {:error, frames, %Cordial.Error{reason: :invalid_frame}} ->
              is_list(frames)

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact BufferProofs.buffer_feed_total format initial max_size chunk requires
      """

    law buffer_fragmentation_invariance(format, initial, max_size, a, b),
      requires:
        format in [:mux, :length, :null, :afc] and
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
                  {:error, frames2, err} -> {:error, frames1 ++ frames2, err}
                end

              {:error, frames1, err} ->
                {:error, frames1, err}
            end

          combined === chunked
        ),
      proof: ~LEAN"""
      exact BufferProofs.buffer_fragmentation_invariance format initial max_size a b requires
      """
  end
end
