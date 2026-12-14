defmodule Cordial.WireTest do
  use ExUnit.Case, async: true

  alias Cordial.Error
  alias Cordial.Wire.{Buffer, LengthFrame, MuxFrame, NullFrame}

  describe "MuxFrame" do
    test "swap16 byte-swaps standard ports and is an involution" do
      assert MuxFrame.swap16(62_078) == 32_498
      assert MuxFrame.swap16(32_498) == 62_078
      assert MuxFrame.swap16(0) == 0
      assert MuxFrame.swap16(0x1234) == 0x3412
      assert MuxFrame.swap16(65_535) == 65_535
    end

    test "encode_raw and decode_raw roundtrip" do
      {:ok, bin} = MuxFrame.encode_raw(1, 8, 42, "hello")
      assert byte_size(bin) == 21
      assert {:ok, {1, 8, 42, "hello"}} = MuxFrame.decode_raw(bin)
    end

    test "encode_plist and decode_plist roundtrip with Pealist" do
      req = %{"MessageType" => "ListDevices", "ProgName" => "cordial"}
      {:ok, bin} = MuxFrame.encode_plist(7, req)
      assert {:ok, %{tag: 7, payload: ^req}} = MuxFrame.decode_plist(bin)
    end

    test "take_raw rejects size smaller than 16 or larger than max" do
      bad_small =
        <<10::unsigned-little-32, 1::unsigned-little-32, 8::unsigned-little-32,
          1::unsigned-little-32>>

      assert {:error, %Error{reason: :invalid_frame, detail: :size_too_small}} =
               MuxFrame.take_raw(bad_small)

      bad_large =
        <<100::unsigned-little-32, 1::unsigned-little-32, 8::unsigned-little-32,
          1::unsigned-little-32>>

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               MuxFrame.take_raw(bad_large, 32)
    end
  end

  describe "LengthFrame" do
    test "encode_raw and decode_raw roundtrip" do
      {:ok, bin} = LengthFrame.encode_raw("abc")
      assert bin == <<0, 0, 0, 3, "abc">>
      assert {:ok, "abc"} = LengthFrame.decode_raw(bin)
    end

    test "encode_plist and decode_plist roundtrip in XML and binary modes" do
      msg = %{"Request" => "QueryType", "Label" => "cordial"}

      {:ok, default_bin} = LengthFrame.encode_plist(msg)
      assert {:ok, ^msg} = LengthFrame.decode_plist(default_bin)

      {:ok, xml_bin} = LengthFrame.encode_plist(msg, :xml)
      assert {:ok, ^msg} = LengthFrame.decode_plist(xml_bin)

      {:ok, bplist_bin} = LengthFrame.encode_plist(msg, :binary)
      assert <<_len::unsigned-big-32, "bplist00", _rest::binary>> = bplist_bin
      assert {:ok, ^msg} = LengthFrame.decode_plist(bplist_bin)
    end

    test "rejects oversized frame" do
      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               LengthFrame.take_raw(<<0, 0, 1, 0, 1, 2>>, 16)
    end
  end

  describe "NullFrame" do
    test "encode_raw and take_raw roundtrip" do
      {:ok, bin} = NullFrame.encode_raw("hello syslog")
      assert bin == <<"hello syslog", 0>>
      assert {:ok, "hello syslog", <<>>} = NullFrame.take_raw(bin)
    end

    test "rejects embedded null on encode and oversized frame on decode" do
      assert {:error, %Error{reason: :invalid_frame, detail: :embedded_null}} =
               NullFrame.encode_raw(<<"a", 0, "b">>)

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               NullFrame.take_raw("12345", 4)

      assert {:more, "1234"} = NullFrame.take_raw("1234", 4)
      assert {:ok, "1234", <<>>} = NullFrame.take_raw(<<"1234", 0>>, 4)
    end
  end

  describe "Buffer fragmentation invariance" do
    test "length-prefixed frames split across arbitrary chunk boundaries" do
      {:ok, f1} = LengthFrame.encode_raw("first")
      {:ok, f2} = LengthFrame.encode_raw("second-frame")
      stream = f1 <> f2 <> <<0, 0, 0, 5, "pa">>

      {:ok, all_frames, all_buf} = Buffer.feed(Buffer.new(:length), stream)
      assert all_frames == ["first", "second-frame"]
      assert all_buf.data == <<0, 0, 0, 5, "pa">>

      for split <- 0..byte_size(stream) do
        <<a::binary-size(split), b::binary>> = stream
        {:ok, fs1, b1} = Buffer.feed(Buffer.new(:length), a)
        {:ok, fs2, b2} = Buffer.feed(b1, b)
        assert fs1 ++ fs2 == all_frames
        assert b2 == all_buf
      end
    end

    test "mux frames split across arbitrary chunk boundaries" do
      {:ok, f1} = MuxFrame.encode_raw(1, 8, 1, "one")
      {:ok, f2} = MuxFrame.encode_raw(1, 8, 2, "two")
      stream = f1 <> f2

      {:ok, all_frames, all_buf} = Buffer.feed(Buffer.new(:mux), stream)
      assert all_frames == [{1, 8, 1, "one"}, {1, 8, 2, "two"}]
      assert all_buf.data == <<>>

      for split <- 0..byte_size(stream) do
        <<a::binary-size(split), b::binary>> = stream
        {:ok, fs1, b1} = Buffer.feed(Buffer.new(:mux), a)
        {:ok, fs2, b2} = Buffer.feed(b1, b)
        assert fs1 ++ fs2 == all_frames
        assert b2 == all_buf
      end
    end

    test "null-delimited frames split across arbitrary chunk boundaries" do
      stream = <<"line1\n", 0, "line2\n", 0, "partial">>

      {:ok, all_frames, all_buf} = Buffer.feed(Buffer.new(:null, 64), stream)
      assert all_frames == ["line1\n", "line2\n"]
      assert all_buf.data == "partial"

      for split <- 0..byte_size(stream) do
        <<a::binary-size(split), b::binary>> = stream
        {:ok, fs1, b1} = Buffer.feed(Buffer.new(:null, 64), a)
        {:ok, fs2, b2} = Buffer.feed(b1, b)
        assert fs1 ++ fs2 == all_frames
        assert b2 == all_buf
      end
    end

    test "returns invalid_input error instead of raising for unsupported buffer format" do
      bad_buf = %Buffer{format: :unknown, data: <<>>, max_frame_size: 64}

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
               Buffer.feed(bad_buf, "hello")
    end
  end
end
