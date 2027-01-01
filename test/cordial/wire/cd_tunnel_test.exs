defmodule Cordial.Wire.CDTunnelTest do
  use ExUnit.Case, async: true

  alias Cordial.Error
  alias Cordial.Wire.{CDTunnel, IPv6Frame}

  defp valid_response_map(overrides \\ %{}) do
    base = %{
      "type" => "serverHandshakeResponse",
      "clientParameters" => %{
        "address" => "fd58:8c92:8961::2",
        "netmask" => "ffff:ffff:ffff:ffff::",
        "mtu" => 16_000
      },
      "serverAddress" => "fd58:8c92:8961::1",
      "serverRSDPort" => 58_783
    }

    Map.merge(base, overrides)
  end

  defp encode_response_frame(map \\ valid_response_map()) do
    {:ok, frame} = map |> JSON.encode!() |> CDTunnel.encode_raw()
    frame
  end

  defp fake_ipv6(payload) do
    len = byte_size(payload)
    <<6::4, 0::28, len::unsigned-big-16, 6::8, 64::8, 0::128, 0::128, payload::binary>>
  end

  describe "constants" do
    test "exposes expected magic, header size, and MTU bounds" do
      assert CDTunnel.magic() == "CDTunnel"
      assert CDTunnel.header_size() == 10
      assert CDTunnel.default_max_frame_size() == 65_535
      assert CDTunnel.default_mtu() == 65_535
      assert CDTunnel.min_mtu() == 1_280
      assert CDTunnel.max_mtu() == 65_535
    end
  end

  describe "raw framing (encode_raw, decode_header, decode_body, take_raw, decode_raw)" do
    test "roundtrips empty, small, and max-size payloads" do
      for payload <- [<<>>, "{}", :binary.copy("a", 256), :binary.copy("z", 65_535)] do
        assert {:ok, wire} = CDTunnel.encode_raw(payload)
        assert byte_size(wire) == 10 + byte_size(payload)
        assert {:ok, ^payload} = CDTunnel.decode_raw(wire)
        assert {:ok, ^payload, "tail"} = CDTunnel.take_raw(<<wire::binary, "tail">>)
      end
    end

    test "enforces max_frame_size and 16-bit wire ceiling" do
      assert {:ok, bin} = CDTunnel.encode_raw("abcd", 4)
      assert {:ok, "abcd"} = CDTunnel.decode_raw(bin, 4)

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               CDTunnel.encode_raw("abcde", 4)

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               CDTunnel.encode_raw(:binary.copy("x", 65_536), 100_000)

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               CDTunnel.decode_raw(bin, 3)

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               CDTunnel.take_raw(bin, 3)

      for bad_max <- [-1, :infinity, nil] do
        assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
                 CDTunnel.encode_raw("ok", bad_max)

        assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
                 CDTunnel.decode_header(<<"CDTunnel", 0::16>>, bad_max)

        assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
                 CDTunnel.take_raw(bin, bad_max)

        assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
                 CDTunnel.decode_raw(bin, bad_max)
      end

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
               CDTunnel.encode_raw(:not_a_binary)
    end

    test "handles partial headers for valid and invalid magic prefixes" do
      valid_header = <<"CDTunnel", 5::unsigned-big-16>>

      for len <- 0..9 do
        partial = binary_part(valid_header, 0, len)
        assert {:more, ^partial} = CDTunnel.take_raw(partial)

        assert {:error, %Error{reason: :invalid_frame, detail: :incomplete_frame}} =
                 CDTunnel.decode_header(partial)

        assert {:error, %Error{reason: :invalid_frame, detail: :incomplete_frame}} =
                 CDTunnel.decode_raw(partial)
      end

      for bad_prefix <- ["X", "CX", "CDX", "CDTuX", "CDTunneX", "BADMAGIC", "BADMAGIC\x00"] do
        assert {:error, %Error{reason: :invalid_frame, detail: :bad_cdtunnel_magic}} =
                 CDTunnel.take_raw(bad_prefix)
      end

      assert {:error, %Error{reason: :invalid_frame, detail: :trailing_bytes}} =
               CDTunnel.decode_header(<<valid_header::binary, 0>>)
    end

    test "handles truncated bodies and trailing bytes identically in incremental and passive paths" do
      {:ok, wire} = CDTunnel.encode_raw("payload-bytes")
      <<header_bin::binary-size(10), body_bin::binary>> = wire

      assert {:ok, %{payload_length: 13} = header} = CDTunnel.decode_header(header_bin)
      assert {:ok, "payload-bytes"} = CDTunnel.decode_body(header, body_bin)

      # Truncated bodies (0..12 bytes)
      for cut <- 0..(byte_size(body_bin) - 1) do
        trunc_body = binary_part(body_bin, 0, cut)
        trunc_frame = <<header_bin::binary, trunc_body::binary>>

        assert {:more, ^trunc_frame} = CDTunnel.take_raw(trunc_frame)

        assert {:error, %Error{reason: :invalid_frame, detail: :incomplete_frame}} =
                 CDTunnel.decode_raw(trunc_frame)

        assert {:error, %Error{reason: :invalid_frame, detail: :incomplete_frame}} =
                 CDTunnel.decode_body(header, trunc_body)
      end

      # Trailing bytes
      assert {:ok, "payload-bytes", "extra"} = CDTunnel.take_raw(<<wire::binary, "extra">>)

      assert {:error, %Error{reason: :invalid_frame, detail: :trailing_bytes}} =
               CDTunnel.decode_raw(<<wire::binary, "extra">>)

      assert {:error, %Error{reason: :invalid_frame, detail: :trailing_bytes}} =
               CDTunnel.decode_body(header, <<body_bin::binary, "extra">>)

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
               CDTunnel.decode_body(%{payload_length: 70_000}, <<>>)

      assert {:error, %Error{reason: :invalid_frame, detail: :invalid_input}} =
               CDTunnel.decode_body(%{payload_length: -1}, <<>>)
    end

    test "shares header validation errors between decode_header and take_raw" do
      bad_magic_header = <<"BADMAGIC", 2::unsigned-big-16>>

      assert CDTunnel.decode_header(bad_magic_header) ==
               {:error, Error.new(:invalid_frame, :bad_cdtunnel_magic)}

      assert CDTunnel.take_raw(<<bad_magic_header::binary, "{}">>) ==
               {:error, Error.new(:invalid_frame, :bad_cdtunnel_magic)}

      oversized_header = <<"CDTunnel", 50::unsigned-big-16>>

      assert CDTunnel.decode_header(oversized_header, 16) ==
               {:error, Error.new(:invalid_frame, :frame_too_large)}

      assert CDTunnel.take_raw(<<oversized_header::binary, "ab">>, 16) ==
               {:error, Error.new(:invalid_frame, :frame_too_large)}
    end
  end

  describe "client handshake encoding and server response decoding" do
    test "encodes clientHandshakeRequest with default and boundary MTUs" do
      assert {:ok, req_frame} = CDTunnel.encode_handshake_request()
      assert {:ok, req_json} = CDTunnel.decode_raw(req_frame)
      assert {:ok, %{"type" => "clientHandshakeRequest", "mtu" => 65_535}} = JSON.decode(req_json)

      for mtu <- [1_280, 1_500, 65_535] do
        assert {:ok, frame} = CDTunnel.encode_handshake_request(mtu)
        assert {:ok, json} = CDTunnel.decode_raw(frame)
        assert {:ok, %{"type" => "clientHandshakeRequest", "mtu" => ^mtu}} = JSON.decode(json)
      end

      for bad_mtu <- [0, 1_279, 65_536, -1, 4_096.0, "4096", nil] do
        assert {:error, %Error{reason: :tunnel_error, detail: {:invalid_mtu, ^bad_mtu}}} =
                 CDTunnel.encode_handshake_request(bad_mtu)
      end
    end

    test "decodes serverHandshakeResponse and caps MTU at requested and supported limits" do
      resp_frame = encode_response_frame()

      assert {:ok,
              %{
                client_address: {0xFD58, 0x8C92, 0x8961, 0, 0, 0, 0, 2},
                prefix_length: 64,
                mtu: 4_096,
                server_address: {0xFD58, 0x8C92, 0x8961, 0, 0, 0, 0, 1},
                server_rsd_port: 58_783
              }} = CDTunnel.decode_handshake_response(resp_frame, 4_096)

      # Exact-length passive read path matches decode_handshake_response
      <<header_bin::binary-size(10), body_bin::binary>> = resp_frame
      assert {:ok, header} = CDTunnel.decode_header(header_bin)

      assert CDTunnel.decode_handshake_body(header, body_bin, 4_096) ==
               CDTunnel.decode_handshake_response(resp_frame, 4_096)

      # Smaller answered MTU is preserved rather than raised
      small_frame =
        encode_response_frame(
          valid_response_map(%{
            "clientParameters" => %{
              "address" => "fd00::2",
              "netmask" => "ffff:ffff:ffff:ffff:ffff:ffff:ffff:ffff",
              "mtu" => 1_280
            }
          })
        )

      assert {:ok, %{mtu: 1_280, prefix_length: 128}} =
               CDTunnel.decode_handshake_response(small_frame, 4_096)

      # Answered and requested MTUs above supported ceiling are capped at max_mtu (65_535)
      huge_mtu_frame =
        encode_response_frame(
          valid_response_map(%{
            "clientParameters" => %{
              "address" => "fd00::2",
              "netmask" => "ffff:ffff:ffff:ffff::",
              "mtu" => 90_000
            }
          })
        )

      assert {:ok, %{mtu: 65_535}} = CDTunnel.decode_handshake_response(huge_mtu_frame, 80_000)
      assert {:ok, 65_535} = CDTunnel.negotiate_mtu(90_000, 80_000)
      assert {:ok, 4_096} = CDTunnel.negotiate_mtu(16_000, 4_096)
      assert {:ok, 1_500} = CDTunnel.negotiate_mtu(1_500, 4_096)
    end

    test "rejects invalid handshake types, malformed JSON, and missing fields" do
      assert {:error, %Error{reason: :invalid_frame, detail: {:invalid_tunnel_json, _}}} =
               CDTunnel.decode_handshake_payload("{not-json")

      assert {:error, %Error{reason: :tunnel_error, detail: {:unexpected_handshake_type, "err"}}} =
               CDTunnel.decode_handshake_payload(~s({"type":"err"}))

      for non_response <- ["{}", "[]", "null", "123", ~s({"foo":"bar"})] do
        assert {:error, %Error{reason: :tunnel_error, detail: :unexpected_handshake_response}} =
                 CDTunnel.decode_handshake_payload(non_response)
      end

      for incomplete <- [
            %{"type" => "serverHandshakeResponse"},
            Map.delete(valid_response_map(), "serverAddress"),
            Map.delete(valid_response_map(), "serverRSDPort"),
            Map.put(valid_response_map(), "clientParameters", %{"address" => "fd00::2"}),
            Map.put(valid_response_map(), "clientParameters", "not-a-map")
          ] do
        assert {:error, %Error{reason: :tunnel_error, detail: :incomplete_tunnel_params}} =
                 incomplete |> JSON.encode!() |> CDTunnel.decode_handshake_payload()
      end
    end

    test "rejects invalid IPv6 addresses, non-contiguous netmasks, bad MTU, and bad RSD ports" do
      for bad_addr <- ["127.0.0.1", "fe80::1%en0", " fd00::1", "", "not-an-ip", 123, nil] do
        bad_client =
          put_in(valid_response_map(), ["clientParameters", "address"], bad_addr)
          |> JSON.encode!()

        assert {:error,
                %Error{reason: :tunnel_error, detail: {:invalid_client_address, ^bad_addr}}} =
                 CDTunnel.decode_handshake_payload(bad_client)

        bad_server =
          valid_response_map(%{"serverAddress" => bad_addr})
          |> JSON.encode!()

        assert {:error,
                %Error{reason: :tunnel_error, detail: {:invalid_server_address, ^bad_addr}}} =
                 CDTunnel.decode_handshake_payload(bad_server)
      end

      for bad_mask <- [
            "ffff:0:ffff::",
            "fffe:8000::",
            "7fff::",
            "::1",
            "ffff::%en0",
            "255.255.0.0",
            "",
            42
          ] do
        assert {:error, %Error{reason: :tunnel_error, detail: {:invalid_netmask, ^bad_mask}}} =
                 CDTunnel.parse_netmask(bad_mask)
      end

      for bad_mtu <- [0, 1_279, -100, 4_096.5, "4096", nil] do
        payload =
          put_in(valid_response_map(), ["clientParameters", "mtu"], bad_mtu)
          |> JSON.encode!()

        assert {:error, %Error{reason: :tunnel_error, detail: {:invalid_mtu, ^bad_mtu}}} =
                 CDTunnel.decode_handshake_payload(payload)
      end

      for bad_requested <- [0, 1_279, -1, :bad] do
        assert {:error, %Error{reason: :tunnel_error, detail: {:invalid_mtu, ^bad_requested}}} =
                 CDTunnel.decode_handshake_payload("{}", bad_requested)

        assert {:error, %Error{reason: :tunnel_error, detail: {:invalid_mtu, ^bad_requested}}} =
                 CDTunnel.take_handshake_response(encode_response_frame(), bad_requested)

        assert {:error, %Error{reason: :tunnel_error, detail: {:invalid_mtu, ^bad_requested}}} =
                 CDTunnel.decode_handshake_response(encode_response_frame(), bad_requested)
      end

      for bad_port <- [0, -1, 65_536, 58_783.0, "58783", nil] do
        payload =
          valid_response_map(%{"serverRSDPort" => bad_port})
          |> JSON.encode!()

        assert {:error, %Error{reason: :tunnel_error, detail: {:invalid_rsd_port, ^bad_port}}} =
                 CDTunnel.decode_handshake_payload(payload)

        assert {:error, %Error{reason: :tunnel_error, detail: {:invalid_rsd_port, ^bad_port}}} =
                 CDTunnel.validate_port(bad_port)
      end

      assert {:ok, 1} = CDTunnel.validate_port(1)
      assert {:ok, 65_535} = CDTunnel.validate_port(65_535)
    end

    test "parses all 0..128 contiguous IPv6 netmasks accurately" do
      for prefix <- 0..128 do
        bits =
          <<Bitwise.bsl(1, prefix) - 1::size(prefix), 0::size(128 - prefix)>>

        <<s1::16, s2::16, s3::16, s4::16, s5::16, s6::16, s7::16, s8::16>> = bits
        tuple = {s1, s2, s3, s4, s5, s6, s7, s8}
        mask_str = tuple |> :inet.ntoa() |> List.to_string()

        assert {:ok, ^prefix} = CDTunnel.netmask_prefix_length(tuple)
        assert {:ok, ^prefix} = CDTunnel.parse_netmask(mask_str)
      end
    end
  end

  describe "handshake-to-packet transition" do
    test "preserves coalesced IPv6 packets across every split boundary" do
      handshake = encode_response_frame()
      p1 = fake_ipv6("syn-packet")
      p2 = fake_ipv6(<<>>)
      p3 = fake_ipv6(:binary.copy("d", 100))
      stream = <<handshake::binary, p1::binary, p2::binary, p3::binary>>

      # Single-shot transition
      assert {:ok, params, rest} = CDTunnel.take_handshake_response(stream, 4_096)
      assert params.mtu == 4_096
      assert params.server_rsd_port == 58_783
      assert {:ok, [^p1, ^p2, ^p3], <<>>} = IPv6Frame.feed(<<>>, rest)

      # Split stream into two arbitrary chunks at every byte offset
      for split <- 0..byte_size(stream) do
        <<chunk1::binary-size(split), chunk2::binary>> = stream

        {got_params, packets, final_rest} =
          case CDTunnel.take_handshake_response(chunk1, 4_096) do
            {:more, partial} ->
              assert {:ok, p, tail} =
                       CDTunnel.take_handshake_response(
                         <<partial::binary, chunk2::binary>>,
                         4_096
                       )

              assert {:ok, pkts, r} = IPv6Frame.feed(<<>>, tail)
              {p, pkts, r}

            {:ok, p, tail1} ->
              assert {:ok, pkts1, r1} = IPv6Frame.feed(<<>>, tail1)
              assert {:ok, pkts2, r2} = IPv6Frame.feed(r1, chunk2)
              {p, pkts1 ++ pkts2, r2}
          end

        assert got_params == params
        assert packets == [p1, p2, p3]
        assert final_rest == <<>>
      end
    end

    test "preserves valid IPv6 prefix packets following a handshake before a malformed packet" do
      handshake = encode_response_frame()
      p1 = fake_ipv6("valid-first")
      bad_ipv4 = <<4::4, 5::4, 0::312>>
      stream = <<handshake::binary, p1::binary, bad_ipv4::binary>>

      assert {:ok, _params, rest} = CDTunnel.take_handshake_response(stream, 4_096)

      assert {:error, [^p1], %Error{reason: :invalid_frame, detail: {:unexpected_ip_version, 4}}} =
               IPv6Frame.feed(<<>>, rest)
    end
  end
end
