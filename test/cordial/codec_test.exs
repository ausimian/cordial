defmodule Cordial.CodecTest do
  use ExUnit.Case, async: true

  alias Cordial.Codec.{Length, Mux}
  alias Cordial.Error
  alias Cordial.Test.TupleCodec
  alias Cordial.Wire.{LengthFrame, MuxFrame}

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
        assert {:ok, ^message} = Mux.decode(frame)
      end
    end

    test "decodes binary-plist mux frames" do
      payload = %{"MessageType" => "Result", "Number" => 0}
      {:ok, bplist} = Pealist.encode_binary(payload)
      {:ok, frame} = MuxFrame.encode_raw(1, 8, 42, bplist)

      assert {:ok, %{tag: 42, payload: ^payload}} = Mux.decode(frame)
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

    test "decode rejects non-binaries, malformed framing, wrong headers, and invalid plists" do
      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
               Mux.decode({:tuple_frame, %{tag: 1, payload: %{}}})

      {:ok, valid} = Mux.encode(%{tag: 1, payload: %{"MessageType" => "Listen"}})
      truncated = binary_part(valid, 0, byte_size(valid) - 1)

      assert {:error, %Error{reason: :invalid_frame, detail: :incomplete_frame}} =
               Mux.decode(truncated)

      assert {:error, %Error{reason: :invalid_frame, detail: :trailing_bytes}} =
               Mux.decode(valid <> <<0>>)

      {:ok, wrong_header} = MuxFrame.encode_raw(1, 9, 1, "<plist/>")

      assert {:error, %Error{reason: :invalid_frame, detail: {:unexpected_mux_header, 1, 9}}} =
               Mux.decode(wrong_header)

      {:ok, bad_plist} = MuxFrame.encode_raw(1, 8, 1, "not a plist")

      assert {:error, %Error{reason: :invalid_frame, detail: {:plist_decode, _}}} =
               Mux.decode(bad_plist)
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
      assert {:ok, ^message} = Length.decode(frame)
    end

    test "decodes binary-plist length-prefixed frames" do
      message = %{"Request" => "QueryType", "Type" => "com.apple.mobile.lockdown"}
      {:ok, bplist_frame} = LengthFrame.encode_plist(message, :binary)

      assert {:ok, ^message} = Length.decode(bplist_frame)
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

    test "decode rejects non-binaries, malformed framing, and invalid plists" do
      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
               Length.decode({:tuple_frame, %{}})

      {:ok, valid} = Length.encode(%{"Request" => "QueryType"})
      truncated = binary_part(valid, 0, byte_size(valid) - 1)

      assert {:error, %Error{reason: :invalid_frame, detail: :incomplete_frame}} =
               Length.decode(truncated)

      assert {:error, %Error{reason: :invalid_frame, detail: :trailing_bytes}} =
               Length.decode(valid <> <<0>>)

      {:ok, bad_plist} = LengthFrame.encode_raw("not a plist")

      assert {:error, %Error{reason: :invalid_frame, detail: {:plist_decode, _}}} =
               Length.decode(bad_plist)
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
        assert {:ok, ^message} = TupleCodec.decode(frame)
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
        assert {:error, %Error{reason: :invalid_frame, detail: :invalid_tuple_frame}} =
                 TupleCodec.decode(invalid)
      end
    end
  end
end
