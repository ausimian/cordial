defmodule Cordial.Wire.IPv6FrameTest do
  use ExUnit.Case, async: true

  alias Cordial.Error
  alias Cordial.Wire.IPv6Frame

  defp fake_ipv6(payload, opts \\ []) do
    tc_fl = Keyword.get(opts, :tc_fl, 0)
    next_header = Keyword.get(opts, :next_header, 6)
    hop_limit = Keyword.get(opts, :hop_limit, 64)
    len = byte_size(payload)

    <<6::4, tc_fl::28, len::unsigned-big-16, next_header::8, hop_limit::8, 0::128, 0::128,
      payload::binary>>
  end

  describe "constants and shared header/body validation" do
    test "exposes expected header size and default max frame size" do
      assert IPv6Frame.header_size() == 40
      assert IPv6Frame.default_max_frame_size() == 65_575
    end

    test "decode_header and decode_body validate exact headers and bodies" do
      pkt = fake_ipv6("hello world", tc_fl: 0x123_4567)
      <<hdr_bin::binary-size(40), body_bin::binary>> = pkt

      assert {:ok, %{payload_length: 11, total_length: 51} = hdr} =
               IPv6Frame.decode_header(hdr_bin)

      assert {:ok, "hello world"} = IPv6Frame.decode_body(hdr, body_bin)
      assert {:ok, ^pkt} = IPv6Frame.decode_raw(pkt)

      # Partial and oversized header slices
      for len <- 0..39 do
        assert {:error, %Error{reason: :invalid_frame, detail: :incomplete_frame}} =
                 IPv6Frame.decode_header(binary_part(hdr_bin, 0, len))
      end

      assert {:error, %Error{reason: :invalid_frame, detail: :trailing_bytes}} =
               IPv6Frame.decode_header(<<hdr_bin::binary, 0>>)

      # Truncated and oversized bodies
      assert {:error, %Error{reason: :invalid_frame, detail: :incomplete_frame}} =
               IPv6Frame.decode_body(hdr, "hello")

      assert {:error, %Error{reason: :invalid_frame, detail: :trailing_bytes}} =
               IPv6Frame.decode_body(hdr, "hello world!")

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
               IPv6Frame.decode_body(%{payload_length: 70_000}, <<>>)
    end

    test "rejects invalid max_frame_size (< 40 or non-integer) and non-binary inputs" do
      pkt = fake_ipv6(<<>>)

      for bad_max <- [-1, 0, 39, :infinity, nil] do
        assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
                 IPv6Frame.decode_header(pkt, bad_max)

        assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
                 IPv6Frame.take_raw(pkt, bad_max)

        assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
                 IPv6Frame.decode_raw(pkt, bad_max)

        assert {:error, [], %Error{reason: :invalid_frame, detail: :invalid_input}} =
                 IPv6Frame.feed(<<>>, pkt, bad_max)
      end

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
               IPv6Frame.take_raw(:not_binary)

      assert {:error, [], %Error{reason: :invalid_frame, detail: :invalid_input}} =
               IPv6Frame.feed(:not_binary, <<>>)
    end
  end

  describe "partial headers, truncated bodies, and oversized frames" do
    test "retains valid partial headers and fails fast on bad version or oversized payload length" do
      pkt = fake_ipv6(:binary.copy("a", 60))

      # Valid partial headers (0..39 bytes)
      for len <- 0..39 do
        partial = binary_part(pkt, 0, len)
        assert {:more, ^partial} = IPv6Frame.take_raw(partial, 100)
        assert {:ok, [], ^partial} = IPv6Frame.feed(<<>>, partial, 100)
        assert byte_size(partial) < 100
      end

      # Bad version fails immediately at 1 byte (for every version nibble != 6)
      for version <- 0..15, version != 6 do
        single = <<version::4, 0xA::4>>

        assert {:error,
                %Error{reason: :invalid_frame, detail: {:unexpected_ip_version, ^version}}} =
                 IPv6Frame.take_raw(single)

        full_bad = <<version::4, 0::316>>

        assert {:error,
                %Error{reason: :invalid_frame, detail: {:unexpected_ip_version, ^version}}} =
                 IPv6Frame.decode_header(full_bad)
      end

      # Oversized packet declared in bytes 4..5 fails immediately at 6 bytes
      oversized_prefix = <<6::4, 0::28, 61::unsigned-big-16>>

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               IPv6Frame.take_raw(oversized_prefix, 100)

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               IPv6Frame.take_raw(fake_ipv6(:binary.copy("x", 61)), 100)

      # Exact boundary succeeds
      exact_max = fake_ipv6(:binary.copy("x", 60))
      assert byte_size(exact_max) == 100
      assert {:ok, ^exact_max} = IPv6Frame.decode_raw(exact_max, 100)

      # Minimum valid max_frame_size (40) accepts empty-payload packet and rejects 1-byte payload
      empty_pkt = fake_ipv6(<<>>)
      assert {:ok, ^empty_pkt} = IPv6Frame.decode_raw(empty_pkt, 40)

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               IPv6Frame.decode_raw(fake_ipv6(<<1>>), 40)
    end

    test "handles truncated bodies and bounds retained input strictly below max_frame_size" do
      pkt = fake_ipv6(:binary.copy("b", 59))
      # byte_size(pkt) == 99; max_frame_size == 100
      for cut <- 40..(byte_size(pkt) - 1) do
        trunc = binary_part(pkt, 0, cut)
        assert {:more, ^trunc} = IPv6Frame.take_raw(trunc, 100)
        assert {:ok, [], ^trunc} = IPv6Frame.feed(<<>>, trunc, 100)
        assert byte_size(trunc) < 100

        assert {:error, %Error{reason: :invalid_frame, detail: :incomplete_frame}} =
                 IPv6Frame.decode_raw(trunc, 100)
      end

      assert {:error, %Error{reason: :invalid_frame, detail: :trailing_bytes}} =
               IPv6Frame.decode_raw(<<pkt::binary, 0>>, 100)
    end
  end

  describe "split, coalesced, and valid-prefix-preserving stream decoding" do
    test "extracts coalesced packets identically across every 2-chunk and 1-byte split" do
      p1 = fake_ipv6("hello")
      p2 = fake_ipv6(<<>>)
      p3 = fake_ipv6(:binary.copy("x", 120))
      trailing = binary_part(fake_ipv6("incomplete"), 0, 43)
      stream = <<p1::binary, p2::binary, p3::binary, trailing::binary>>

      assert {:ok, [^p1, ^p2, ^p3], ^trailing} = IPv6Frame.feed(<<>>, stream, 256)

      # 1-byte-at-a-time fragmentation
      {byte_packets, byte_rest} =
        stream
        |> :binary.bin_to_list()
        |> Enum.reduce({[], <<>>}, fn byte, {acc, buf} ->
          assert {:ok, frames, next_buf} = IPv6Frame.feed(buf, <<byte>>, 256)
          assert byte_size(next_buf) < 256
          {acc ++ frames, next_buf}
        end)

      assert byte_packets == [p1, p2, p3]
      assert byte_rest == trailing

      # Every 2-way split boundary
      for split <- 0..byte_size(stream) do
        <<a::binary-size(split), b::binary>> = stream
        assert {:ok, fs1, r1} = IPv6Frame.feed(<<>>, a, 256)
        assert byte_size(r1) < 256
        assert {:ok, fs2, r2} = IPv6Frame.feed(r1, b, 256)
        assert byte_size(r2) < 256
        assert fs1 ++ fs2 == [p1, p2, p3]
        assert r2 == trailing
      end
    end

    test "delivers complete packets preceding a malformed frame exactly once across all splits" do
      p1 = fake_ipv6("one")
      p2 = fake_ipv6("two-payload")

      for {malformed, expected_err} <- [
            {<<4::4, 5::4, 0::312>>, Error.new(:invalid_frame, {:unexpected_ip_version, 4})},
            {fake_ipv6(:binary.copy("z", 120)), Error.new(:invalid_frame, :frame_too_large)}
          ] do
        stream = <<p1::binary, p2::binary, malformed::binary>>

        assert {:error, [^p1, ^p2], ^expected_err} = IPv6Frame.feed(<<>>, stream, 100)

        for split <- 0..byte_size(stream) do
          <<a::binary-size(split), b::binary>> = stream

          chunked =
            case IPv6Frame.feed(<<>>, a, 100) do
              {:ok, fs1, r1} ->
                case IPv6Frame.feed(r1, b, 100) do
                  {:ok, fs2, r2} -> {:ok, fs1 ++ fs2, r2}
                  {:error, fs2, err} -> {:error, fs1 ++ fs2, err}
                end

              {:error, fs1, err} ->
                {:error, fs1, err}
            end

          assert chunked == {:error, [p1, p2], expected_err}
        end
      end
    end
  end
end
