defmodule Cordial.CodecTest do
  use ExUnit.Case, async: true

  alias Cordial.Codec.{Length, Mux}
  alias Cordial.Error
  alias Cordial.Test.TupleCodec
  alias Cordial.Wire.{LengthFrame, MuxFrame}

  @max 16 * 1024 * 1024

  # Decodes `frame` as one chunk with a fresh state and expects nothing left over.
  defp decode_one(codec, frame, max \\ @max) do
    case codec.decode(codec.new(max), frame) do
      {:ok, [message], state} ->
        refute codec.buffered?(state)
        {:ok, message}

      {:error, [], err} ->
        {:error, err}
    end
  end

  defp feed_bytes(codec, bytes) do
    for <<byte <- bytes>>, reduce: {[], codec.new(@max)} do
      {acc, state} ->
        {:ok, messages, state} = codec.decode(state, <<byte>>)
        {acc ++ messages, state}
    end
  end

  describe "Cordial.Codec.Mux" do
    test "roundtrips mux plist messages including tag bounds" do
      for {tag, payload} <- [
            {0, %{"MessageType" => "Listen", "ProgName" => "cordial"}},
            {7, %{"MessageType" => "Result", "Number" => 0}},
            {0xFFFF_FFFF,
             %{
               "MessageType" => "Attached",
               "DeviceID" => 1,
               "Properties" => %{
                 "SerialNumber" => "00008110-00123456",
                 "NetworkAddress" => %Pealist.Data{bytes: <<16, 2, 0, 0, 127, 0, 0, 1>>}
               }
             }}
          ] do
        message = %{tag: tag, payload: payload}
        assert {:ok, frame} = Mux.encode(message)
        assert is_binary(frame)
        assert {:ok, ^message} = decode_one(Mux, frame)
      end
    end

    test "decodes binary-plist mux frames" do
      payload = %{"MessageType" => "Result", "Number" => 0}
      {:ok, bplist} = Pealist.encode_binary(payload)
      {:ok, frame} = MuxFrame.encode_raw(1, 8, 42, bplist)

      assert {:ok, %{tag: 42, payload: ^payload}} = decode_one(Mux, frame)
    end

    test "encode rejects invalid message shapes, out-of-range tags, and unencodable plists" do
      for invalid <- [
            nil,
            "raw",
            {1, %{}},
            %{tag: 1},
            %{payload: %{}},
            %{tag: 1, payload: %{}, extra: true},
            %Error{reason: :invalid_frame, detail: :x}
          ] do
        assert {:error, %Error{reason: :invalid_frame, detail: :invalid_mux_message}} =
                 Mux.encode(invalid)
      end

      for bad_tag <- [-1, 0x1_0000_0000, "1", nil] do
        assert {:error, %Error{reason: :invalid_frame, detail: :invalid_header}} =
                 Mux.encode(%{tag: bad_tag, payload: %{}})
      end

      for bad_payload <- [
            %{atom_key: 1},
            [1 | 2],
            %Pealist.Data{bytes: :not_a_binary},
            %Pealist.Real{value: :invalid}
          ] do
        assert {:error, %Error{reason: :invalid_frame, detail: {:plist_encode, _}}} =
                 Mux.encode(%{tag: 1, payload: bad_payload})
      end
    end

    test "encode rejects plist frames exceeding the 16 MiB decode limit" do
      # 13 MiB of raw bytes expands past 16 MiB after base64 XML serialization
      oversized_data = %Pealist.Data{bytes: :binary.copy(<<0>>, 13 * 1024 * 1024)}

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               Mux.encode(%{tag: 1, payload: %{"Blob" => oversized_data}})
    end

    test "decode buffers fragments and returns coalesced frames in order" do
      first = %{tag: 1, payload: %{"MessageType" => "Result", "Number" => 0}}
      second = %{tag: 0, payload: %{"MessageType" => "Detached", "DeviceID" => 3}}
      {:ok, f1} = Mux.encode(first)
      {:ok, f2} = Mux.encode(second)

      assert {[^first, ^second], state} = feed_bytes(Mux, f1 <> f2)
      refute Mux.buffered?(state)

      split = byte_size(f1) + 3
      <<head::binary-size(split), tail::binary>> = f1 <> f2
      assert {:ok, [^first], state} = Mux.decode(Mux.new(@max), head)
      assert Mux.buffered?(state)
      assert {:ok, [^second], state} = Mux.decode(state, tail)
      refute Mux.buffered?(state)
    end

    test "decode rejects non-binaries, malformed framing, wrong headers, and invalid plists" do
      assert {:error, [], %Error{reason: :invalid_frame, detail: :invalid_input}} =
               Mux.decode(Mux.new(@max), {:tuple_frame, %{tag: 1, payload: %{}}})

      message = %{tag: 1, payload: %{"MessageType" => "Listen"}}
      {:ok, valid} = Mux.encode(message)

      assert {:error, [^message], %Error{reason: :invalid_frame, detail: :size_too_small}} =
               Mux.decode(Mux.new(@max), valid <> <<0::little-32, 0::96>>)

      {:ok, wrong_header} = MuxFrame.encode_raw(1, 9, 1, "<plist/>")

      assert {:error, %Error{reason: :invalid_frame, detail: {:unexpected_mux_header, 1, 9}}} =
               decode_one(Mux, wrong_header)

      {:ok, bad_plist} = MuxFrame.encode_raw(1, 8, 1, "not a plist")

      assert {:error, [^message], %Error{reason: :invalid_frame, detail: {:plist_decode, _}}} =
               Mux.decode(Mux.new(@max), valid <> bad_plist <> valid)
    end

    test "new/1 honors custom max_frame_size below and above 16 MiB" do
      small_payload = %{"MessageType" => "Result", "Number" => 0}
      {:ok, small_frame} = Mux.encode(%{tag: 1, payload: small_payload})
      exact_size = byte_size(small_frame)

      assert {:ok, %{tag: 1, payload: ^small_payload}} =
               decode_one(Mux, small_frame, exact_size)

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               decode_one(Mux, small_frame, exact_size - 1)

      blob = %Pealist.Data{bytes: :binary.copy(<<0>>, 16 * 1024 * 1024 + 1024)}
      large_payload = %{"MessageType" => "Result", "Blob" => blob}
      {:ok, bplist} = Pealist.encode_binary(large_payload)
      max_limit = 17 * 1024 * 1024
      {:ok, large_frame} = MuxFrame.encode_raw(1, 8, 5, bplist, max_limit)
      assert byte_size(large_frame) > 16 * 1024 * 1024

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               decode_one(Mux, large_frame)

      assert {:ok, %{tag: 5, payload: ^large_payload}} = decode_one(Mux, large_frame, max_limit)
    end
  end

  describe "Cordial.Codec.Length" do
    test "roundtrips XML length-prefixed plist messages" do
      message = %{
        "Label" => "cordial",
        "ProtocolVersion" => "2",
        "Request" => "StartSession",
        "EnableSessionSSL" => true,
        "Port" => 62_078,
        "HostCertificate" => %Pealist.Data{bytes: <<1, 2, 3, 4>>}
      }

      assert {:ok, frame} = Length.encode(message)
      assert is_binary(frame)
      assert {:ok, ^message} = decode_one(Length, frame)
    end

    test "decodes binary-plist length-prefixed frames" do
      message = %{"Request" => "QueryType", "Type" => "com.apple.mobile.lockdown"}
      {:ok, bplist_frame} = LengthFrame.encode_plist(message, :binary)

      assert {:ok, ^message} = decode_one(Length, bplist_frame)
    end

    test "encode rejects unencodable and malformed plist terms" do
      for bad_payload <- [
            %{atom_key: "nope"},
            :unsupported_atom,
            [1 | 2],
            %{"Data" => %Pealist.Data{bytes: :not_a_binary}},
            %{"Real" => %Pealist.Real{value: :invalid}},
            %{"Date" => %Pealist.Date{seconds_since_2001: :invalid}}
          ] do
        assert {:error, %Error{reason: :invalid_frame, detail: {:plist_encode, _}}} =
                 Length.encode(bad_payload)
      end
    end

    test "decode buffers fragments and reports leftover bytes" do
      first = %{"Request" => "QueryType"}
      second = %{"Type" => "com.apple.mobile.lockdown"}
      {:ok, f1} = Length.encode(first)
      {:ok, f2} = Length.encode(second)

      assert {[^first, ^second], state} = feed_bytes(Length, f1 <> f2)
      refute Length.buffered?(state)

      assert {:ok, [^first], state} = Length.decode(Length.new(@max), f1 <> <<0>>)
      assert Length.buffered?(state)
    end

    test "decode rejects non-binaries, oversized frames, and invalid plists" do
      assert {:error, [], %Error{reason: :invalid_frame, detail: :invalid_input}} =
               Length.decode(Length.new(@max), {:tuple_frame, %{}})

      message = %{"Request" => "QueryType"}
      {:ok, valid} = Length.encode(message)

      assert {:error, [^message], %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               Length.decode(Length.new(byte_size(valid)), valid <> <<0xFFFF_FFFF::32>>)

      {:ok, bad_plist} = LengthFrame.encode_raw("not a plist")

      assert {:error, [^message], %Error{reason: :invalid_frame, detail: {:plist_decode, _}}} =
               Length.decode(Length.new(@max), valid <> bad_plist)
    end

    test "new/1 honors custom max_frame_size below and above 16 MiB" do
      small_msg = %{"Type" => "com.apple.mobile.lockdown"}
      {:ok, small_frame} = Length.encode(small_msg)
      payload_size = byte_size(small_frame) - 4

      assert {:ok, ^small_msg} = decode_one(Length, small_frame, payload_size)

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               decode_one(Length, small_frame, payload_size - 1)

      blob = %Pealist.Data{bytes: :binary.copy(<<0>>, 16 * 1024 * 1024 + 1024)}
      large_msg = %{"Value" => blob}
      {:ok, bplist} = Pealist.encode_binary(large_msg)
      max_limit = 17 * 1024 * 1024
      {:ok, large_frame} = LengthFrame.encode_raw(bplist, max_limit)
      assert byte_size(bplist) > 16 * 1024 * 1024

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               decode_one(Length, large_frame)

      assert {:ok, ^large_msg} = decode_one(Length, large_frame, max_limit)
    end
  end

  describe "Cordial.Test.TupleCodec" do
    test "roundtrips protocol messages and lightweight verification terms" do
      for message <- [
            %{tag: 1, payload: %{"MessageType" => "Listen"}},
            %{"Request" => "StartService", "Service" => "com.apple.syslog_relay"},
            {:ping, 1},
            :ok,
            nil
          ] do
        assert {:ok, {:tuple_frame, ^message} = frame} = TupleCodec.encode(message)
        assert {:ok, ^message} = decode_one(TupleCodec, frame)
      end
    end

    test "decode rejects non-tuple frames, wrong tags, and wrong arity" do
      for invalid <- [
            nil,
            "binary frame",
            %{tag: 1, payload: %{}},
            {:frame, %{"Request" => "QueryType"}},
            {:other, :msg},
            {:tuple_frame},
            {:tuple_frame, :a, :b}
          ] do
        assert {:error, [], %Error{reason: :invalid_frame, detail: :invalid_tuple_frame}} =
                 TupleCodec.decode(TupleCodec.new(@max), invalid)
      end
    end
  end
end
