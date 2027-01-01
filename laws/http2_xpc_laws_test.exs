defmodule Cordial.HTTP2XPCLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Cordial.Wire.{HTTP2, XPC}

  laws "HTTP2" do
    postlude "postlude/http2"

    law http2_data_roundtrip(stream_id, payload, end_stream),
      requires:
        is_integer(stream_id) and stream_id > 0 and stream_id <= 0x7FFF_FFFF and
          is_binary(payload) and byte_size(payload) <= 0xFF_FFFF and
          is_boolean(end_stream),
      ensures:
        (
          frame = HTTP2.data_frame(stream_id, payload, end_stream)

          case HTTP2.encode_frame(frame) do
            {:ok, bin} ->
              HTTP2.decode_frame(bin) === {:ok, frame} and
                HTTP2.decode_data_payload(frame) === {:ok, payload}

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact HTTP2Proofs.http2_data_roundtrip stream_id payload end_stream requires
      """

    law http2_headers_roundtrip(stream_id, header_block, end_stream),
      requires:
        is_integer(stream_id) and stream_id > 0 and stream_id <= 0x7FFF_FFFF and
          is_binary(header_block) and byte_size(header_block) <= 0xFF_FFFF and
          is_boolean(end_stream),
      ensures:
        (
          frame = HTTP2.headers_frame(stream_id, header_block, end_stream)

          case HTTP2.encode_frame(frame) do
            {:ok, bin} ->
              HTTP2.decode_frame(bin) === {:ok, frame} and
                HTTP2.decode_headers_payload(frame) === {:ok, header_block}

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact HTTP2Proofs.http2_headers_roundtrip stream_id header_block end_stream requires
      """

    law http2_settings_ack_roundtrip(max_frame_size),
      requires: is_integer(max_frame_size) and max_frame_size >= 0,
      ensures:
        (
          frame = HTTP2.settings_ack_frame()

          case HTTP2.encode_frame(frame, max_frame_size) do
            {:ok, bin} -> HTTP2.decode_frame(bin, max_frame_size) === {:ok, frame}
            _ -> false
          end
        ),
      proof: ~LEAN"""
      exact HTTP2Proofs.http2_settings_ack_roundtrip max_frame_size requires
      """

    law http2_window_update_roundtrip(stream_id, increment),
      requires:
        is_integer(stream_id) and stream_id >= 0 and stream_id <= 0x7FFF_FFFF and
          is_integer(increment) and increment > 0 and increment <= 0x7FFF_FFFF,
      ensures:
        (
          frame = HTTP2.window_update_frame(stream_id, increment)

          case HTTP2.encode_frame(frame) do
            {:ok, bin} ->
              HTTP2.decode_frame(bin) === {:ok, frame} and
                HTTP2.decode_window_update(frame) === {:ok, increment}

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact HTTP2Proofs.http2_window_update_roundtrip stream_id increment requires
      """

    law http2_rst_stream_roundtrip(stream_id, error_code),
      requires:
        is_integer(stream_id) and stream_id > 0 and stream_id <= 0x7FFF_FFFF and
          is_integer(error_code) and error_code >= 0 and error_code <= 0xFFFF_FFFF,
      ensures:
        (
          frame = HTTP2.rst_stream_frame(stream_id, error_code)

          case HTTP2.encode_frame(frame) do
            {:ok, bin} ->
              HTTP2.decode_frame(bin) === {:ok, frame} and
                HTTP2.decode_rst_stream(frame) === {:ok, error_code}

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact HTTP2Proofs.http2_rst_stream_roundtrip stream_id error_code requires
      """

    law http2_ping_ack_roundtrip(ping_data),
      requires: is_binary(ping_data) and byte_size(ping_data) === 8,
      ensures:
        (
          frame = HTTP2.ping_ack_frame(ping_data)

          case HTTP2.encode_frame(frame) do
            {:ok, bin} ->
              HTTP2.decode_frame(bin) === {:ok, frame} and
                HTTP2.decode_ping(frame) === {:ok, ping_data}

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact HTTP2Proofs.http2_ping_ack_roundtrip ping_data requires
      """

    law http2_rejects_settings_ack_with_payload(payload),
      requires: is_binary(payload) and byte_size(payload) > 0 and byte_size(payload) <= 0xFF_FFFF,
      ensures:
        HTTP2.take_raw(
          <<byte_size(payload)::unsigned-big-24, 4, 1, 0::1, 0::31, payload::binary>>
        ) ===
          {:error, Cordial.Error.new(:invalid_frame, :invalid_settings_ack)},
      proof: ~LEAN"""
      exact HTTP2Proofs.http2_rejects_settings_ack_with_payload payload requires
      """

    law http2_rejects_oversized(stream_id, payload, max_frame_size),
      requires:
        is_integer(stream_id) and stream_id > 0 and stream_id <= 0x7FFF_FFFF and
          is_binary(payload) and is_integer(max_frame_size) and max_frame_size >= 0 and
          byte_size(payload) > max_frame_size,
      ensures:
        HTTP2.encode_frame(HTTP2.data_frame(stream_id, payload), max_frame_size) ===
          {:error, Cordial.Error.new(:invalid_frame, :frame_too_large)},
      proof: ~LEAN"""
      exact HTTP2Proofs.http2_rejects_oversized stream_id payload max_frame_size requires
      """

    law http2_take_raw_incomplete_header(buf, max_frame_size),
      requires:
        is_binary(buf) and byte_size(buf) < 9 and
          is_integer(max_frame_size) and max_frame_size >= 0,
      ensures: HTTP2.take_raw(buf, max_frame_size) === {:more, buf},
      proof: ~LEAN"""
      exact HTTP2Proofs.http2_take_raw_incomplete_header buf max_frame_size requires
      """

    law http2_rejects_data_stream_zero(payload),
      requires: is_binary(payload) and byte_size(payload) <= 0xFF_FFFF,
      ensures:
        HTTP2.take_raw(
          <<byte_size(payload)::unsigned-big-24, 0, 0, 0::1, 0::31, payload::binary>>
        ) ===
          {:error, Cordial.Error.new(:invalid_frame, {:invalid_stream_id, :data, 0})},
      proof: ~LEAN"""
      exact HTTP2Proofs.http2_rejects_data_stream_zero payload requires
      """

    law http2_rejects_settings_nonzero_stream(stream_id),
      requires: is_integer(stream_id) and stream_id > 0 and stream_id <= 0x7FFF_FFFF,
      ensures:
        HTTP2.take_raw(<<0::unsigned-big-24, 4, 0, 0::1, stream_id::31>>) ===
          {:error, Cordial.Error.new(:invalid_frame, {:invalid_stream_id, :settings, stream_id})},
      proof: ~LEAN"""
      exact HTTP2Proofs.http2_rejects_settings_nonzero_stream stream_id requires
      """
  end

  laws "HTTP2.feed" do
    postlude "postlude/http2_feed"
    termination_suffix &Cordial.Wire.HTTP2.drain/3, ~LEAN"partial_fixpoint"

    law http2_feed_total(initial, max_size, chunk),
      requires:
        is_binary(initial) and is_binary(chunk) and
          is_integer(max_size) and max_size >= 0,
      ensures:
        (case HTTP2.feed(initial, chunk, max_size) do
           {:ok, frames, rest} -> is_list(frames) and is_binary(rest)
           {:error, frames, %Cordial.Error{reason: :invalid_frame}} -> is_list(frames)
           _ -> false
         end),
      proof: ~LEAN"""
      exact HTTP2FeedProofs.http2_feed_total initial max_size chunk requires
      """

    law http2_feed_fragmentation_invariance(initial, max_size, a, b),
      requires:
        is_binary(initial) and is_binary(a) and is_binary(b) and
          is_integer(max_size) and max_size >= 0,
      ensures:
        (
          combined = HTTP2.feed(initial, <<a::binary, b::binary>>, max_size)

          chunked =
            case HTTP2.feed(initial, a, max_size) do
              {:ok, frames1, rest1} ->
                case HTTP2.feed(rest1, b, max_size) do
                  {:ok, frames2, rest2} -> {:ok, frames1 ++ frames2, rest2}
                  {:error, frames2, err} -> {:error, frames1 ++ frames2, err}
                end

              {:error, frames1, err} ->
                {:error, frames1, err}
            end

          combined === chunked
        ),
      proof: ~LEAN"""
      exact HTTP2FeedProofs.http2_feed_fragmentation_invariance initial max_size a b requires
      """
  end

  laws "XPC" do
    postlude "postlude/xpc"
    termination_suffix &Cordial.Wire.XPC.encode_value/3, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.XPC.encode_array/5, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.XPC.encode_dict/5, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.XPC.decode_value/3, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.XPC.decode_by_type/4, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.XPC.decode_array_field/3, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.XPC.decode_dict_field/3, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.XPC.decode_file_transfer/3, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.XPC.decode_array/5, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.XPC.decode_dict/5, ~LEAN"partial_fixpoint"

    law xpc_header_only_roundtrip(msg_id, flags),
      requires:
        is_integer(msg_id) and msg_id >= 0 and msg_id <= 0xFFFF_FFFF_FFFF_FFFF and
          is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF,
      ensures:
        (case XPC.encode_message(nil, msg_id, flags) do
           {:ok, bin} -> XPC.decode_message(bin) === {:ok, %{id: msg_id, flags: flags, body: nil}}
           _ -> false
         end),
      proof: ~LEAN"""
      exact XPCProofs.xpc_header_only_roundtrip msg_id flags requires
      """

    law xpc_empty_dict_control_roundtrip(msg_id),
      requires: is_integer(msg_id) and msg_id >= 0 and msg_id <= 0xFFFF_FFFF_FFFF_FFFF,
      ensures:
        (case XPC.encode_message(%{}, msg_id, []) do
           {:ok, bin} -> XPC.decode_message(bin) === {:ok, %{id: msg_id, flags: 1, body: %{}}}
           _ -> false
         end),
      proof: ~LEAN"""
      exact XPCProofs.xpc_empty_dict_control_roundtrip msg_id requires
      """

    law xpc_null_roundtrip(max_body_size, max_depth),
      requires:
        is_integer(max_body_size) and max_body_size >= 12 and
          is_integer(max_depth) and max_depth >= 0,
      ensures:
        (case XPC.encode_object(nil, max_body_size, max_depth) do
           {:ok, bin} -> XPC.decode_object(bin, max_body_size, max_depth) === {:ok, nil}
           _ -> false
         end),
      proof: ~LEAN"""
      exact XPCProofs.xpc_null_roundtrip max_body_size max_depth requires
      """

    law xpc_bool_roundtrip(b),
      requires: is_boolean(b),
      ensures:
        (case XPC.encode_object(b) do
           {:ok, bin} -> XPC.decode_object(bin) === {:ok, b}
           _ -> false
         end),
      proof: ~LEAN"""
      exact XPCProofs.xpc_bool_roundtrip b requires
      """

    law xpc_i64_roundtrip(n),
      requires: is_integer(n) and n >= -0x8000_0000_0000_0000 and n <= 0x7FFF_FFFF_FFFF_FFFF,
      ensures:
        (case XPC.encode_object(n) do
           {:ok, bin} -> XPC.decode_object(bin) === {:ok, n}
           _ -> false
         end),
      proof: ~LEAN"""
      exact XPCProofs.xpc_i64_roundtrip n requires
      """

    law xpc_u64_roundtrip(n),
      requires: is_integer(n) and n >= 0 and n <= 0xFFFF_FFFF_FFFF_FFFF,
      ensures:
        (case XPC.encode_object({:unsigned, n}) do
           {:ok, bin} -> XPC.decode_object(bin) === {:ok, {:unsigned, n}}
           _ -> false
         end),
      proof: ~LEAN"""
      exact XPCProofs.xpc_u64_roundtrip n requires
      """

    law xpc_date_roundtrip(ns),
      requires: is_integer(ns) and ns >= -0x8000_0000_0000_0000 and ns <= 0x7FFF_FFFF_FFFF_FFFF,
      ensures:
        (case XPC.encode_object({:date, ns}) do
           {:ok, bin} -> XPC.decode_object(bin) === {:ok, {:date, ns}}
           _ -> false
         end),
      proof: ~LEAN"""
      exact XPCProofs.xpc_date_roundtrip ns requires
      """

    law xpc_uuid_roundtrip(uuid),
      requires: is_binary(uuid) and byte_size(uuid) === 16,
      ensures:
        (case XPC.encode_object({:uuid, uuid}) do
           {:ok, bin} -> XPC.decode_object(bin) === {:ok, {:uuid, uuid}}
           _ -> false
         end),
      proof: ~LEAN"""
      exact XPCProofs.xpc_uuid_roundtrip uuid requires
      """

    law xpc_data_roundtrip(data),
      requires: is_binary(data) and byte_size(data) <= 16_777_196,
      ensures:
        (case XPC.encode_object({:data, data}) do
           {:ok, bin} -> XPC.decode_object(bin) === {:ok, {:data, data}}
           _ -> false
         end),
      proof: ~LEAN"""
      exact XPCProofs.xpc_data_roundtrip data requires
      """

    law xpc_take_message_incomplete_header(buf, max_body_size),
      requires:
        is_binary(buf) and byte_size(buf) < 24 and
          is_integer(max_body_size) and max_body_size >= 0,
      ensures: XPC.take_message(buf, max_body_size) === {:more, buf},
      proof: ~LEAN"""
      exact XPCProofs.xpc_take_message_incomplete_header buf max_body_size requires
      """

    law xpc_take_message_incomplete_body(flags, body_len, msg_id, rest, max_body_size),
      requires:
        is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
          is_integer(body_len) and body_len >= 8 and body_len <= 0xFFFF_FFFF_FFFF_FFFF and
          is_integer(msg_id) and msg_id >= 0 and msg_id <= 0xFFFF_FFFF_FFFF_FFFF and
          is_binary(rest) and
          is_integer(max_body_size) and body_len <= max_body_size and
          byte_size(rest) < body_len,
      ensures:
        (
          buf =
            <<0x29B0_0B92::unsigned-little-32, flags::unsigned-little-32,
              body_len::unsigned-little-64, msg_id::unsigned-little-64, rest::binary>>

          XPC.take_message(buf, max_body_size) === {:more, buf}
        ),
      proof: ~LEAN"""
      exact XPCProofs.xpc_take_message_incomplete_body flags body_len msg_id rest max_body_size requires
      """

    law xpc_take_message_rejects_oversized(flags, body_len, msg_id, rest, max_body_size),
      requires:
        is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
          is_integer(body_len) and body_len >= 0 and body_len <= 0xFFFF_FFFF_FFFF_FFFF and
          is_integer(msg_id) and msg_id >= 0 and msg_id <= 0xFFFF_FFFF_FFFF_FFFF and
          is_binary(rest) and
          is_integer(max_body_size) and max_body_size >= 0 and
          body_len > max_body_size,
      ensures:
        (
          buf =
            <<0x29B0_0B92::unsigned-little-32, flags::unsigned-little-32,
              body_len::unsigned-little-64, msg_id::unsigned-little-64, rest::binary>>

          XPC.take_message(buf, max_body_size) ===
            {:error, Cordial.Error.new(:invalid_frame, :frame_too_large)}
        ),
      proof: ~LEAN"""
      exact XPCProofs.xpc_take_message_rejects_oversized flags body_len msg_id rest max_body_size requires
      """

    law xpc_take_message_rejects_bad_magic(magic, rest, max_body_size),
      requires:
        is_integer(magic) and magic >= 0 and magic <= 0xFFFF_FFFF and
          magic !== 0x29B0_0B92 and
          is_binary(rest) and byte_size(rest) >= 20 and
          is_integer(max_body_size) and max_body_size >= 0,
      ensures:
        XPC.take_message(<<magic::unsigned-little-32, rest::binary>>, max_body_size) ===
          {:error, Cordial.Error.new(:invalid_frame, :invalid_xpc_header)},
      proof: ~LEAN"""
      exact XPCProofs.xpc_take_message_rejects_bad_magic magic rest max_body_size requires
      """

    law xpc_decode_object_rejects_oversized(bin, max_body_size),
      requires:
        is_binary(bin) and is_integer(max_body_size) and max_body_size >= 0 and
          byte_size(bin) > max_body_size,
      ensures:
        XPC.decode_object(bin, max_body_size) ===
          {:error, Cordial.Error.new(:invalid_frame, :frame_too_large)},
      proof: ~LEAN"""
      exact XPCProofs.xpc_decode_object_rejects_oversized bin max_body_size requires
      """

    law xpc_decode_object_rejects_trailing(trailing),
      requires:
        is_binary(trailing) and byte_size(trailing) > 0 and byte_size(trailing) <= 16_777_204,
      ensures:
        XPC.decode_object(
          <<0x4213_3742::unsigned-little-32, 5::unsigned-little-32, 0x1000::unsigned-little-32,
            trailing::binary>>
        ) === {:error, Cordial.Error.new(:invalid_frame, :trailing_xpc_data)},
      proof: ~LEAN"""
      exact XPCProofs.xpc_decode_object_rejects_trailing trailing requires
      """

    law xpc_decode_object_rejects_bad_container_length(type_tag, byte_len, count),
      requires:
        type_tag in [0x0000_E000, 0x0000_F000] and
          is_integer(byte_len) and byte_len >= 0 and byte_len <= 0xFFFF_FFFF and
          (byte_len < 4 or rem(byte_len, 4) != 0) and
          is_integer(count) and count >= 0 and count <= 0xFFFF_FFFF,
      ensures:
        XPC.decode_object(
          <<0x4213_3742::unsigned-little-32, 5::unsigned-little-32, type_tag::unsigned-little-32,
            byte_len::unsigned-little-32, count::unsigned-little-32>>
        ) === {:error, Cordial.Error.new(:invalid_frame, :invalid_xpc_container_length)},
      proof: ~LEAN"""
      exact XPCProofs.xpc_decode_object_rejects_bad_container_length type_tag byte_len count requires
      """

    law xpc_max_depth_rejected(val, max_body_size),
      requires: is_integer(max_body_size) and max_body_size >= 32,
      ensures:
        XPC.encode_object([val], max_body_size, 0) ===
          {:error, Cordial.Error.new(:invalid_frame, :xpc_max_depth)} and
          XPC.decode_object(
            <<0x4213_3742::unsigned-little-32, 5::unsigned-little-32,
              0x0000_E000::unsigned-little-32, 16::unsigned-little-32, 1::unsigned-little-32,
              0x0000_E000::unsigned-little-32, 4::unsigned-little-32, 0::unsigned-little-32>>,
            max_body_size,
            0
          ) === {:error, Cordial.Error.new(:invalid_frame, :xpc_max_depth)},
      proof: ~LEAN"""
      exact XPCProofs.xpc_max_depth_rejected val max_body_size requires
      """
  end
end
