defmodule Cordial.Wire.HTTP2Test do
  use ExUnit.Case, async: true

  alias Cordial.Error
  alias Cordial.Wire.HTTP2

  describe "constants and RFC 9113 hand-checked wire vectors" do
    test "matches the exact 24-byte RFC 9113 §3.4 client connection preface" do
      expected =
        <<0x50, 0x52, 0x49, 0x20, 0x2A, 0x20, 0x48, 0x54, 0x54, 0x50, 0x2F, 0x32, 0x2E, 0x30,
          0x0D, 0x0A, 0x0D, 0x0A, 0x53, 0x4D, 0x0D, 0x0A, 0x0D, 0x0A>>

      assert HTTP2.preface() == expected
      assert byte_size(HTTP2.preface()) == 24
      assert HTTP2.header_size() == 9
      assert HTTP2.default_max_frame_size() == 0xFF_FFFF
    end

    test "encodes and decodes hand-checked RFC 9113 SETTINGS, WINDOW_UPDATE, HEADERS, PING, RST_STREAM, GOAWAY, and DATA frames" do
      # SETTINGS: INITIAL_WINDOW_SIZE (0x0004) = 1_048_576 (0x00100000),
      #           MAX_CONCURRENT_STREAMS (0x0003) = 100 (0x00000064)
      settings_wire =
        <<0x00, 0x00, 0x0C, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x00, 0x10, 0x00,
          0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x64>>

      settings_frame =
        HTTP2.settings_frame(initial_window_size: 1_048_576, max_concurrent_streams: 100)

      assert {:ok, ^settings_wire} = HTTP2.encode_frame(settings_frame)
      assert {:ok, ^settings_frame} = HTTP2.decode_frame(settings_wire)

      assert {:ok, [initial_window_size: 1_048_576, max_concurrent_streams: 100]} =
               HTTP2.decode_settings(settings_frame)

      # SETTINGS ACK (len=0, type=0x4, flags=0x1, stream=0)
      settings_ack_wire = <<0x00, 0x00, 0x00, 0x04, 0x01, 0x00, 0x00, 0x00, 0x00>>
      assert {:ok, ^settings_ack_wire} = HTTP2.encode_frame(HTTP2.settings_ack_frame())
      assert {:ok, ack_frame} = HTTP2.decode_frame(settings_ack_wire)
      assert HTTP2.ack?(ack_frame)
      assert {:ok, []} = HTTP2.decode_settings(ack_frame)

      # WINDOW_UPDATE on stream 0, increment 983_041 (0x000F0001)
      win_wire = <<0x00, 0x00, 0x04, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x00, 0x01>>
      win_frame = HTTP2.window_update_frame(0, 983_041)
      assert {:ok, ^win_wire} = HTTP2.encode_frame(win_frame)
      assert {:ok, ^win_frame} = HTTP2.decode_frame(win_wire)
      assert {:ok, 983_041} = HTTP2.decode_window_update(win_frame)

      # Empty HEADERS opening stream 1 with END_HEADERS (0x04)
      headers_wire = <<0x00, 0x00, 0x00, 0x01, 0x04, 0x00, 0x00, 0x00, 0x01>>
      headers_frame = HTTP2.headers_frame(1)
      assert {:ok, ^headers_wire} = HTTP2.encode_frame(headers_frame)
      assert {:ok, ^headers_frame} = HTTP2.decode_frame(headers_wire)
      assert HTTP2.end_headers?(headers_frame)
      refute HTTP2.end_stream?(headers_frame)
      assert {:ok, <<>>} = HTTP2.decode_headers_payload(headers_frame)

      # PING ACK (len=8, type=0x6, flags=0x1, stream=0)
      opaque = <<0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08>>

      ping_ack_wire =
        <<0x00, 0x00, 0x08, 0x06, 0x01, 0x00, 0x00, 0x00, 0x00, opaque::binary>>

      ping_ack = HTTP2.ping_ack_frame(opaque)
      assert {:ok, ^ping_ack_wire} = HTTP2.encode_frame(ping_ack)
      assert {:ok, ^ping_ack} = HTTP2.decode_frame(ping_ack_wire)
      assert HTTP2.ack?(ping_ack)
      assert {:ok, ^opaque} = HTTP2.decode_ping(ping_ack)

      # RST_STREAM on stream 3 with CANCEL (0x8)
      rst_wire = <<0x00, 0x00, 0x04, 0x03, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x08>>
      rst_frame = HTTP2.rst_stream_frame(3, 0x8)
      assert {:ok, ^rst_wire} = HTTP2.encode_frame(rst_frame)
      assert {:ok, ^rst_frame} = HTTP2.decode_frame(rst_wire)
      assert {:ok, 0x8} = HTTP2.decode_rst_stream(rst_frame)

      # GOAWAY: last_stream_id=3, error_code=2 (INTERNAL_ERROR), debug="err"
      goaway_wire =
        <<0x00, 0x00, 0x0B, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00,
          0x00, 0x00, 0x02, "err">>

      goaway_frame = HTTP2.goaway_frame(3, 2, "err")
      assert {:ok, ^goaway_wire} = HTTP2.encode_frame(goaway_frame)
      assert {:ok, ^goaway_frame} = HTTP2.decode_frame(goaway_wire)

      assert {:ok, %{last_stream_id: 3, error_code: 2, debug_data: "err"}} =
               HTTP2.decode_goaway(goaway_frame)

      # DATA on stream 1 with END_STREAM (0x01)
      data_wire = <<0x00, 0x00, 0x04, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01, "test">>
      data_frame = HTTP2.data_frame(1, "test", true)
      assert {:ok, ^data_wire} = HTTP2.encode_frame(data_frame)
      assert {:ok, ^data_frame} = HTTP2.decode_frame(data_wire)
      assert HTTP2.end_stream?(data_frame)
      assert {:ok, "test"} = HTTP2.decode_data_payload(data_frame)
    end

    test "ignores reserved R bits on receipt per RFC 9113 §4.1, §6.8, §6.9" do
      # DATA header with R=1 on stream 1
      data_with_r = <<0x00, 0x00, 0x02, 0x00, 0x00, 0x80, 0x00, 0x00, 0x01, "ok">>
      assert {:ok, %{type: :data, stream_id: 1, payload: "ok"}} = HTTP2.decode_frame(data_with_r)

      # WINDOW_UPDATE with R=1 in both header and payload
      wu_with_r = <<0x00, 0x00, 0x04, 0x08, 0x00, 0x80, 0x00, 0x00, 0x01, 0x80, 0x00, 0x00, 0x10>>
      assert {:ok, wu_frame} = HTTP2.decode_frame(wu_with_r)
      assert wu_frame.stream_id == 1
      assert {:ok, 16} = HTTP2.decode_window_update(wu_frame)

      # GOAWAY with R=1 in last_stream_id
      goaway_with_r =
        <<0x00, 0x00, 0x08, 0x07, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80, 0x00, 0x00, 0x05, 0x00,
          0x00, 0x00, 0x00>>

      assert {:ok, goaway_frame} = HTTP2.decode_frame(goaway_with_r)
      assert goaway_frame.stream_id == 0

      assert {:ok, %{last_stream_id: 5, error_code: 0, debug_data: <<>>}} =
               HTTP2.decode_goaway(goaway_frame)
    end

    test "preserves unknown extension frame types and unknown SETTINGS IDs" do
      ext = %{type: {:unknown, 0xFA}, flags: 0x03, stream_id: 0, payload: <<1, 2, 3>>}
      assert {:ok, wire} = HTTP2.encode_frame(ext)
      assert {:ok, ^ext} = HTTP2.decode_frame(wire)

      custom_settings = HTTP2.settings_frame([{0x1234, 42}, {:enable_push, 0}])
      assert {:ok, wire} = HTTP2.encode_frame(custom_settings)
      assert {:ok, decoded} = HTTP2.decode_frame(wire)
      assert {:ok, [{0x1234, 42}, {:enable_push, 0}]} = HTTP2.decode_settings(decoded)
    end
  end

  describe "incremental decoding and fragmentation invariance" do
    test "roundtrips coalesced and byte-by-byte fragmented frames identically" do
      frames = [
        HTTP2.settings_frame(
          initial_window_size: 1_048_576,
          max_concurrent_streams: 100,
          max_frame_size: 16_384
        ),
        HTTP2.settings_ack_frame(),
        HTTP2.window_update_frame(0, 983_041),
        HTTP2.headers_frame(1),
        HTTP2.data_frame(1, "payload-data"),
        HTTP2.ping_frame(<<9, 8, 7, 6, 5, 4, 3, 2>>),
        HTTP2.ping_ack_frame(<<1, 2, 3, 4, 5, 6, 7, 8>>),
        HTTP2.rst_stream_frame(3, 0x8),
        HTTP2.goaway_frame(3, 0, "bye")
      ]

      wire = Enum.map_join(frames, &HTTP2.encode_frame!/1)
      assert {:ok, ^frames, <<>>} = HTTP2.feed(<<>>, wire)

      {byte_decoded, final_buf} =
        wire
        |> :binary.bin_to_list()
        |> Enum.reduce({[], <<>>}, fn byte, {acc, buf} ->
          assert {:ok, chunk_frames, next_buf} = HTTP2.feed(buf, <<byte>>)
          {acc ++ chunk_frames, next_buf}
        end)

      assert byte_decoded == frames
      assert final_buf == <<>>
    end

    test "preserves prefix frames before a trailing framing or size error" do
      first = HTTP2.settings_ack_frame()
      oversized = HTTP2.data_frame(1, :binary.copy("z", 64))

      assert {:error, [^first], %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               HTTP2.feed(
                 <<>>,
                 <<HTTP2.encode_frame!(first)::binary, HTTP2.encode_frame!(oversized)::binary>>,
                 32
               )

      bad_stream_settings = <<0::unsigned-big-24, 0x04, 0x00, 0::1, 1::31>>

      assert {:error, [^first],
              %Error{reason: :invalid_frame, detail: {:invalid_stream_id, :settings, 1}}} =
               HTTP2.feed(
                 <<>>,
                 <<HTTP2.encode_frame!(first)::binary, bad_stream_settings::binary>>
               )
    end
  end

  describe "padding and HEADERS priority handling" do
    test "strips RFC 9113 DATA padding and rejects invalid pad lengths" do
      padded = %{type: :data, flags: 0x08, stream_id: 1, payload: <<3, "abc", 0, 0, 0>>}
      assert HTTP2.padded?(padded)
      assert {:ok, wire} = HTTP2.encode_frame(padded)
      assert {:ok, ^padded} = HTTP2.decode_frame(wire)
      assert {:ok, "abc"} = HTTP2.decode_data_payload(padded)

      # Zero-length data with padding (pad_len == byte_size(rest)) is valid per RFC 9113 §6.1
      zero_data = %{type: :data, flags: 0x08, stream_id: 1, payload: <<2, 0, 0>>}
      assert {:ok, wire} = HTTP2.encode_frame(zero_data)
      assert {:ok, ^zero_data} = HTTP2.decode_frame(wire)
      assert {:ok, <<>>} = HTTP2.decode_data_payload(zero_data)

      # Empty payload with PADDED set
      empty_padded_wire = <<0::24, 0x00, 0x08, 0::1, 1::31>>

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_http2_padding}} =
               HTTP2.decode_frame(empty_padded_wire)

      # Pad length exceeds remaining payload bytes
      bad_padded_wire = <<4::24, 0x00, 0x08, 0::1, 1::31, 10, "abc">>

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_http2_padding}} =
               HTTP2.decode_frame(bad_padded_wire)

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_http2_padding}} =
               HTTP2.decode_data_payload(%{
                 type: :data,
                 flags: 0x08,
                 stream_id: 1,
                 payload: <<10, "abc">>
               })
    end

    test "validates and decodes HEADERS with PADDED and PRIORITY flags" do
      # PADDED (0x08) + PRIORITY (0x20) + END_HEADERS (0x04)
      flags = 0x2C
      priority_bytes = <<0::1, 0::31, 15>>
      header_block = <<0x82, 0x86>>
      payload = <<2, priority_bytes::binary, header_block::binary, 0, 0>>
      frame = %{type: :headers, flags: flags, stream_id: 1, payload: payload}

      assert HTTP2.padded?(frame)
      assert HTTP2.priority?(frame)
      assert {:ok, wire} = HTTP2.encode_frame(frame)
      assert {:ok, ^frame} = HTTP2.decode_frame(wire)
      assert {:ok, ^header_block} = HTTP2.decode_headers_payload(frame)

      # Padding consumes into priority bytes -> invalid
      bad_pad = <<6::24, 0x01, 0x2C, 0::1, 1::31, 2, 0, 0, 0, 0, 0>>

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_http2_padding}} =
               HTTP2.decode_frame(bad_pad)

      # PRIORITY set without 5 bytes
      short_priority = <<4::24, 0x01, 0x24, 0::1, 1::31, 0, 0, 0, 0>>

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_headers_length}} =
               HTTP2.decode_frame(short_priority)
    end
  end

  describe "stream ID, control-frame, and bounds validation" do
    test "rejects stream ID violations across connection and stream frames" do
      # Stream-level frames on stream 0
      for {type_code, type_atom, payload} <- [
            {0x0, :data, <<>>},
            {0x1, :headers, <<>>},
            {0x2, :priority, <<0::40>>},
            {0x3, :rst_stream, <<0::32>>},
            {0x5, :push_promise, <<0::32>>},
            {0x9, :continuation, <<>>}
          ] do
        wire = <<byte_size(payload)::24, type_code, 0, 0::1, 0::31, payload::binary>>

        assert {:error,
                %Error{reason: :invalid_frame, detail: {:invalid_stream_id, ^type_atom, 0}}} =
                 HTTP2.take_raw(wire)
      end

      # Connection-level frames on non-zero stream
      for {type_code, type_atom, payload} <- [
            {0x4, :settings, <<>>},
            {0x6, :ping, <<0::64>>},
            {0x7, :goaway, <<0::64>>}
          ] do
        wire = <<byte_size(payload)::24, type_code, 0, 0::1, 1::31, payload::binary>>

        assert {:error,
                %Error{reason: :invalid_frame, detail: {:invalid_stream_id, ^type_atom, 1}}} =
                 HTTP2.take_raw(wire)
      end
    end

    test "rejects control-frame length and payload constraint violations" do
      # SETTINGS ACK with non-zero length
      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_settings_ack}} =
               HTTP2.take_raw(<<6::24, 0x4, 0x1, 0::32, 0::48>>)

      # SETTINGS length not multiple of 6
      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_settings_length}} =
               HTTP2.take_raw(<<5::24, 0x4, 0x0, 0::32, 0::40>>)

      # SETTINGS invalid ENABLE_PUSH (2)
      assert {:error,
              %Error{reason: :invalid_frame, detail: {:invalid_setting_value, :enable_push, 2}}} =
               HTTP2.take_raw(<<6::24, 0x4, 0x0, 0::32, 0x0002::16, 2::32>>)

      # SETTINGS invalid INITIAL_WINDOW_SIZE (2^31)
      assert {:error,
              %Error{
                reason: :invalid_frame,
                detail: {:invalid_setting_value, :initial_window_size, 0x8000_0000}
              }} =
               HTTP2.take_raw(<<6::24, 0x4, 0x0, 0::32, 0x0004::16, 0x8000_0000::32>>)

      # SETTINGS invalid MAX_FRAME_SIZE (< 16_384 and > 16_777_215)
      assert {:error,
              %Error{
                reason: :invalid_frame,
                detail: {:invalid_setting_value, :max_frame_size, 16_383}
              }} =
               HTTP2.take_raw(<<6::24, 0x4, 0x0, 0::32, 0x0005::16, 16_383::32>>)

      assert {:error,
              %Error{
                reason: :invalid_frame,
                detail: {:invalid_setting_value, :max_frame_size, 16_777_216}
              }} =
               HTTP2.take_raw(<<6::24, 0x4, 0x0, 0::32, 0x0005::16, 16_777_216::32>>)

      # PING length != 8
      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_ping_length}} =
               HTTP2.take_raw(<<7::24, 0x6, 0x0, 0::32, 0::56>>)

      # WINDOW_UPDATE length != 4
      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_window_update}} =
               HTTP2.take_raw(<<3::24, 0x8, 0x0, 0::32, 0::24>>)

      # WINDOW_UPDATE increment == 0
      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_window_update}} =
               HTTP2.take_raw(<<4::24, 0x8, 0x0, 0::32, 0::32>>)

      # RST_STREAM length != 4
      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_rst_stream}} =
               HTTP2.take_raw(<<2::24, 0x3, 0x0, 0::1, 1::31, 0::16>>)

      # GOAWAY length < 8
      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_goaway}} =
               HTTP2.take_raw(<<7::24, 0x7, 0x0, 0::32, 0::56>>)

      # PRIORITY length != 5
      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_priority_length}} =
               HTTP2.take_raw(<<4::24, 0x2, 0x0, 0::1, 1::31, 0::32>>)

      # PUSH_PROMISE too short
      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_push_promise_length}} =
               HTTP2.take_raw(<<3::24, 0x5, 0x0, 0::1, 1::31, 0::24>>)

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_http2_padding}} =
               HTTP2.take_raw(<<5::24, 0x5, 0x8, 0::1, 1::31, 1, 0::32>>)
    end

    test "rejects incomplete frames, trailing bytes, oversized frames, and invalid inputs" do
      {:ok, wire} = HTTP2.encode_frame(HTTP2.data_frame(1, "abcd"))

      assert {:more, <<0, 0, 4>>} = HTTP2.take_raw(<<0, 0, 4>>)
      assert {:more, partial} = HTTP2.take_raw(binary_part(wire, 0, byte_size(wire) - 1))
      assert byte_size(partial) == byte_size(wire) - 1

      assert {:error, %Error{reason: :invalid_frame, detail: :incomplete_frame}} =
               HTTP2.decode_frame(partial)

      assert {:error, %Error{reason: :invalid_frame, detail: :trailing_bytes}} =
               HTTP2.decode_frame(<<wire::binary, 0>>)

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               HTTP2.encode_frame(HTTP2.data_frame(1, "abcd"), 3)

      assert_raise Error, fn ->
        HTTP2.encode_frame!(HTTP2.data_frame(1, "abcd"), 3)
      end

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_http2_type}} =
               HTTP2.encode_frame(%{type: :bogus, flags: 0, stream_id: 1, payload: <<>>})

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
               HTTP2.encode_frame(:not_a_frame)

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
               HTTP2.take_raw(<<>>, -1)

      assert {:error, [], %Error{reason: :invalid_frame, detail: :invalid_input}} =
               HTTP2.feed(<<>>, <<>>, -1)
    end
  end
end
