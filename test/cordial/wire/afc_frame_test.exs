defmodule Cordial.Wire.AFCFrameTest do
  use ExUnit.Case, async: true

  alias Cordial.Error
  alias Cordial.Wire.{AFCFrame, Buffer}

  describe "constants and status_reason/1" do
    test "exposes expected header size, magic, and read-only opcodes" do
      assert AFCFrame.header_size() == 40
      assert AFCFrame.magic() == "CFA6LPAA"
      assert AFCFrame.op_status() == 0x01
      assert AFCFrame.op_data() == 0x02
      assert AFCFrame.op_read_dir() == 0x03
      assert AFCFrame.op_get_file_info() == 0x0A
      assert AFCFrame.op_file_open() == 0x0D
      assert AFCFrame.op_file_open_res() == 0x0E
      assert AFCFrame.op_file_read() == 0x0F
      assert AFCFrame.op_file_close() == 0x14
      assert AFCFrame.mode_rdonly() == 1
    end

    test "maps all defined afc_error_t codes and preserves unknown codes" do
      expected = [
        {0, :ok},
        {1, :unknown_error},
        {2, :op_header_invalid},
        {3, :no_resources},
        {4, :read_error},
        {5, :write_error},
        {6, :unknown_packet_type},
        {7, :invalid_arg},
        {8, :object_not_found},
        {9, :object_is_dir},
        {10, :perm_denied},
        {11, :service_not_connected},
        {12, :op_timeout},
        {13, :too_much_data},
        {14, :end_of_data},
        {15, :op_not_supported},
        {16, :object_exists},
        {17, :object_busy},
        {18, :no_space_left},
        {19, :op_would_block},
        {20, :io_error},
        {21, :op_interrupted},
        {22, :op_in_progress},
        {23, :internal_error},
        {30, :mux_error},
        {31, :no_mem},
        {32, :not_enough_data},
        {33, :dir_not_empty}
      ]

      for {code, atom} <- expected do
        assert AFCFrame.status_reason(code) == atom
      end

      assert AFCFrame.status_reason(24) == {:code, 24}
      assert AFCFrame.status_reason(99) == {:code, 99}
    end
  end

  describe "encode_raw/4,5 and decode_raw/1,2" do
    test "roundtrips empty, header-only, data-only, and split frames" do
      cases = [
        {AFCFrame.op_status(), 0, <<0::unsigned-little-64>>, <<>>},
        {AFCFrame.op_data(), 1, <<>>, <<>>},
        {AFCFrame.op_data(), 2, <<>>, "hello world"},
        {AFCFrame.op_read_dir(), 3, "/DCIM\0", <<>>},
        # Future OP_FILE_WRITE (0x10) split: handle in header_payload, bytes in data_payload
        {0x10, 0xFFFF_FFFF_FFFF_FFFF, <<7::unsigned-little-64>>, "file-data"}
      ]

      for {op, pkt, hdr, data} <- cases do
        assert {:ok, wire} = AFCFrame.encode_raw(op, pkt, hdr, data)
        assert byte_size(wire) == 40 + byte_size(hdr) + byte_size(data)

        assert {:ok,
                %AFCFrame{
                  operation: ^op,
                  packet_num: ^pkt,
                  header_payload: ^hdr,
                  data_payload: ^data
                }} = AFCFrame.decode_raw(wire)
      end
    end

    test "enforces max_frame_size and header bounds on encode_raw" do
      assert {:ok, bin} = AFCFrame.encode_raw(1, 1, <<>>, <<>>, 40)
      assert byte_size(bin) == 40

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               AFCFrame.encode_raw(1, 1, "a", <<>>, 40)

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
               AFCFrame.encode_raw(1, 1, <<>>, <<>>, 39)

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_header}} =
               AFCFrame.encode_raw(-1, 1, <<>>, <<>>)

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_header}} =
               AFCFrame.encode_raw(1, 0x1_0000_0000_0000_0000, <<>>, <<>>)
    end

    test "rejects incomplete frames and trailing bytes on decode_raw" do
      {:ok, wire} = AFCFrame.encode_raw(AFCFrame.op_data(), 5, <<>>, "abc")

      assert {:error, %Error{reason: :invalid_frame, detail: :incomplete_frame}} =
               AFCFrame.decode_raw(binary_part(wire, 0, byte_size(wire) - 1))

      assert {:error, %Error{reason: :invalid_frame, detail: :trailing_bytes}} =
               AFCFrame.decode_raw(<<wire::binary, 0>>)

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
               AFCFrame.decode_raw(wire, 39)
    end
  end

  describe "decode_header/1,2 and decode_body/2" do
    test "validates magic, this_length, entire_length, max_frame_size, and strict OP_DATA" do
      bad_magic =
        <<"BADMAGIC", 40::unsigned-little-64, 40::unsigned-little-64, 1::unsigned-little-64,
          1::unsigned-little-64>>

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_magic}} =
               AFCFrame.decode_header(bad_magic)

      small_this =
        <<"CFA6LPAA", 40::unsigned-little-64, 39::unsigned-little-64, 1::unsigned-little-64,
          1::unsigned-little-64>>

      assert {:error, %Error{reason: :invalid_frame, detail: :this_length_too_small}} =
               AFCFrame.decode_header(small_this)

      small_entire =
        <<"CFA6LPAA", 44::unsigned-little-64, 48::unsigned-little-64, 1::unsigned-little-64,
          1::unsigned-little-64>>

      assert {:error, %Error{reason: :invalid_frame, detail: :entire_length_too_small}} =
               AFCFrame.decode_header(small_entire)

      oversized =
        <<"CFA6LPAA", 101::unsigned-little-64, 40::unsigned-little-64, 1::unsigned-little-64,
          2::unsigned-little-64>>

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               AFCFrame.decode_header(oversized, 100)

      bad_op_data =
        <<"CFA6LPAA", 48::unsigned-little-64, 44::unsigned-little-64, 1::unsigned-little-64,
          2::unsigned-little-64>>

      assert {:error, %Error{reason: :invalid_frame, detail: :unexpected_header_payload}} =
               AFCFrame.decode_header(bad_op_data)

      assert {:error, %Error{reason: :invalid_frame, detail: :incomplete_frame}} =
               AFCFrame.decode_header(<<"CFA6LPAA">>)

      assert {:error, %Error{reason: :invalid_frame, detail: :trailing_bytes}} =
               AFCFrame.decode_header(<<bad_magic::binary, 0>>)
    end

    test "decode_body/2 splits header_payload and data_payload and rejects bad sizes or OP_DATA header" do
      hdr = %{entire_length: 49, this_length: 44, packet_num: 9, operation: 0x10}

      assert {:ok,
              %AFCFrame{
                operation: 0x10,
                packet_num: 9,
                header_payload: "abcd",
                data_payload: "12345"
              }} = AFCFrame.decode_body(hdr, "abcd12345")

      assert {:error, %Error{reason: :invalid_frame, detail: :incomplete_frame}} =
               AFCFrame.decode_body(hdr, "abcd")

      assert {:error, %Error{reason: :invalid_frame, detail: :trailing_bytes}} =
               AFCFrame.decode_body(hdr, "abcd123456")

      bad_data_hdr = %{entire_length: 48, this_length: 44, packet_num: 9, operation: 2}

      assert {:error, %Error{reason: :invalid_frame, detail: :unexpected_header_payload}} =
               AFCFrame.decode_body(bad_data_hdr, "12345678")
    end
  end

  describe "Buffer :afc integration" do
    test "extracts coalesced and byte-by-byte fragmented frames identically" do
      {:ok, f1} = AFCFrame.encode_raw(AFCFrame.op_status(), 1, <<0::unsigned-little-64>>, <<>>)
      {:ok, f2} = AFCFrame.encode_raw(AFCFrame.op_data(), 2, <<>>, "payload")

      {:ok, f3} =
        AFCFrame.encode_raw(AFCFrame.op_file_open_res(), 3, <<7::unsigned-little-64>>, <<>>)

      stream = <<f1::binary, f2::binary, f3::binary>>

      buf = Buffer.new(:afc)
      assert {:ok, frames_all, %Buffer{data: <<>>}} = Buffer.feed(buf, stream)
      assert length(frames_all) == 3

      {frames_frag, rest_buf} =
        stream
        |> :binary.bin_to_list()
        |> Enum.reduce({[], Buffer.new(:afc)}, fn byte, {acc, b} ->
          assert {:ok, fs, next_b} = Buffer.feed(b, <<byte>>)
          {acc ++ fs, next_b}
        end)

      assert frames_frag == frames_all
      assert rest_buf.data == <<>>
    end

    test "preserves prefix frames before a trailing malformed AFC header" do
      {:ok, good} = AFCFrame.encode_raw(AFCFrame.op_data(), 1, <<>>, "ok")

      bad =
        <<"BADMAGIC", 40::unsigned-little-64, 40::unsigned-little-64, 2::unsigned-little-64,
          1::unsigned-little-64>>

      assert {:error, [%AFCFrame{packet_num: 1, data_payload: "ok"}],
              %Error{reason: :invalid_frame, detail: :invalid_magic}} =
               Buffer.feed(Buffer.new(:afc), <<good::binary, bad::binary>>)
    end
  end

  describe "decode_null_strings/1 and decode_kv_pairs/1" do
    test "decodes NUL-terminated string lists and rejects unterminated trailing bytes" do
      assert {:ok, []} == AFCFrame.decode_null_strings(<<>>)
      assert {:ok, [""]} == AFCFrame.decode_null_strings(<<0>>)

      assert {:ok, [".", "..", "DCIM", "Books"]} ==
               AFCFrame.decode_null_strings(".\0..\0DCIM\0Books\0")

      assert {:ok, ["k", ""]} == AFCFrame.decode_null_strings("k\0\0")

      assert {:error, %Error{reason: :invalid_frame, detail: :unterminated_string}} =
               AFCFrame.decode_null_strings("no-nul")

      assert {:error, %Error{reason: :invalid_frame, detail: :unterminated_string}} =
               AFCFrame.decode_null_strings("ok\0trailing")
    end

    test "decodes key/value pairs and rejects odd token counts or unterminated bytes" do
      assert {:ok, %{}} == AFCFrame.decode_kv_pairs(<<>>)

      assert {:ok, %{"st_size" => "1024", "st_ifmt" => "S_IFREG", "empty" => ""}} ==
               AFCFrame.decode_kv_pairs("st_size\01024\0st_ifmt\0S_IFREG\0empty\0\0")

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_file_info}} =
               AFCFrame.decode_kv_pairs("orphan\0")

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_file_info}} =
               AFCFrame.decode_kv_pairs("a\0b\0orphan\0")

      assert {:error, %Error{reason: :invalid_frame, detail: :unterminated_string}} =
               AFCFrame.decode_kv_pairs("a\0b")
    end
  end
end
