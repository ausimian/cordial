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

    test "encode_raw enforces max_frame_size boundary and default 16 MiB limit" do
      assert {:ok, empty_frame} = MuxFrame.encode_raw(1, 8, 1, <<>>, 16)
      assert byte_size(empty_frame) == 16
      assert {:ok, {1, 8, 1, <<>>}} = MuxFrame.decode_raw(empty_frame, 16)

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               MuxFrame.encode_raw(1, 8, 1, <<0>>, 16)

      payload16 = :binary.copy(<<"x">>, 16)
      assert {:ok, exact_custom} = MuxFrame.encode_raw(1, 8, 2, payload16, 32)
      assert byte_size(exact_custom) == 32
      assert {:ok, {1, 8, 2, ^payload16}} = MuxFrame.decode_raw(exact_custom, 32)

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               MuxFrame.encode_raw(1, 8, 2, <<payload16::binary, "x">>, 32)

      max_default_payload = :binary.copy(<<"a">>, 16 * 1024 * 1024 - 16)
      assert {:ok, max_frame} = MuxFrame.encode_raw(1, 8, 3, max_default_payload)
      assert byte_size(max_frame) == 16 * 1024 * 1024
      assert {:ok, {1, 8, 3, ^max_default_payload}} = MuxFrame.decode_raw(max_frame)

      oversized_payload = <<max_default_payload::binary, "a">>

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               MuxFrame.encode_raw(1, 8, 3, oversized_payload)
    end

    test "encode_raw rejects invalid max_frame_size and invalid header fields" do
      for bad_max <- [-1, 0, 15, :infinity, nil] do
        assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
                 MuxFrame.encode_raw(1, 8, 1, "hello", bad_max)
      end

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_header}} =
               MuxFrame.encode_raw(-1, 8, 1, "hello")

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_header}} =
               MuxFrame.encode_raw(1, 8, 1, :not_binary)
    end

    test "encode_plist and decode_plist roundtrip with Pealist" do
      req = %{"MessageType" => "ListDevices", "ProgName" => "cordial"}
      {:ok, bin} = MuxFrame.encode_plist(7, req)
      assert {:ok, %{tag: 7, payload: ^req}} = MuxFrame.decode_plist(bin)
    end

    test "encode_plist enforces max_frame_size boundary and validates limit" do
      req = %{"MessageType" => "ListDevices", "ProgName" => "cordial"}
      {:ok, bin} = MuxFrame.encode_plist(7, req)
      exact_size = byte_size(bin)

      assert {:ok, ^bin} = MuxFrame.encode_plist(7, req, exact_size)
      assert {:ok, %{tag: 7, payload: ^req}} = MuxFrame.decode_plist(bin, exact_size)

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               MuxFrame.encode_plist(7, req, exact_size - 1)

      for bad_max <- [0, 15, :bad] do
        assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
                 MuxFrame.encode_plist(7, req, bad_max)
      end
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

    test "preserves extracted prefix frames on trailing framing errors across arbitrary splits" do
      # :length format — valid frames followed by oversized length header
      {:ok, lf1} = LengthFrame.encode_raw("first", 32)
      {:ok, lf2} = LengthFrame.encode_raw("second", 32)
      bad_len_stream = lf1 <> lf2 <> <<100::unsigned-big-32, "xxxx">>

      assert {:error, ["first", "second"],
              %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               Buffer.feed(Buffer.new(:length, 32), bad_len_stream)

      for split <- 0..byte_size(bad_len_stream) do
        <<a::binary-size(split), b::binary>> = bad_len_stream

        chunked =
          case Buffer.feed(Buffer.new(:length, 32), a) do
            {:ok, fs1, b1} ->
              case Buffer.feed(b1, b) do
                {:ok, fs2, b2} -> {:ok, fs1 ++ fs2, b2}
                {:error, fs2, err} -> {:error, fs1 ++ fs2, err}
              end

            {:error, fs1, err} ->
              {:error, fs1, err}
          end

        assert chunked ==
                 {:error, ["first", "second"], Error.new(:invalid_frame, :frame_too_large)}
      end

      # :mux format — valid frame followed by size_too_small header
      {:ok, mf1} = MuxFrame.encode_raw(1, 8, 1, "one", 64)

      bad_mux_header =
        <<4::unsigned-little-32, 1::unsigned-little-32, 8::unsigned-little-32,
          2::unsigned-little-32>>

      bad_mux_stream = mf1 <> bad_mux_header

      assert {:error, [{1, 8, 1, "one"}], %Error{reason: :invalid_frame, detail: :size_too_small}} =
               Buffer.feed(Buffer.new(:mux, 64), bad_mux_stream)

      for split <- 0..byte_size(bad_mux_stream) do
        <<a::binary-size(split), b::binary>> = bad_mux_stream

        chunked =
          case Buffer.feed(Buffer.new(:mux, 64), a) do
            {:ok, fs1, b1} ->
              case Buffer.feed(b1, b) do
                {:ok, fs2, b2} -> {:ok, fs1 ++ fs2, b2}
                {:error, fs2, err} -> {:error, fs1 ++ fs2, err}
              end

            {:error, fs1, err} ->
              {:error, fs1, err}
          end

        assert chunked ==
                 {:error, [{1, 8, 1, "one"}], Error.new(:invalid_frame, :size_too_small)}
      end

      # :null format — valid entries followed by oversized entry
      bad_null_stream = <<"ok1", 0, "ok2", 0, "12345", 0>>

      assert {:error, ["ok1", "ok2"], %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               Buffer.feed(Buffer.new(:null, 4), bad_null_stream)

      for split <- 0..byte_size(bad_null_stream) do
        <<a::binary-size(split), b::binary>> = bad_null_stream

        chunked =
          case Buffer.feed(Buffer.new(:null, 4), a) do
            {:ok, fs1, b1} ->
              case Buffer.feed(b1, b) do
                {:ok, fs2, b2} -> {:ok, fs1 ++ fs2, b2}
                {:error, fs2, err} -> {:error, fs1 ++ fs2, err}
              end

            {:error, fs1, err} ->
              {:error, fs1, err}
          end

        assert chunked ==
                 {:error, ["ok1", "ok2"], Error.new(:invalid_frame, :frame_too_large)}
      end
    end

    test "returns invalid_input error instead of raising for unsupported buffer format" do
      bad_buf = %Buffer{format: :unknown, data: <<>>, max_frame_size: 64}

      assert {:error, [], %Error{reason: :invalid_frame, detail: :invalid_input}} =
               Buffer.feed(bad_buf, "hello")
    end
  end
end
