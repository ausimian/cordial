defmodule Cordial.CDTunnelIPv6LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Cordial.Wire.{CDTunnel, IPv6Frame}

  laws "CDTunnel" do
    postlude "postlude/cd_tunnel"

    law cd_tunnel_raw_roundtrip(payload, max_frame_size),
      requires:
        is_binary(payload) and is_integer(max_frame_size) and max_frame_size >= 0 and
          byte_size(payload) <= max_frame_size and byte_size(payload) <= 65_535,
      ensures:
        (case CDTunnel.encode_raw(payload, max_frame_size) do
           {:ok, bin} -> CDTunnel.decode_raw(bin, max_frame_size) === {:ok, payload}
           _ -> false
         end),
      proof: ~LEAN"""
      exact CDTunnelProofs.cd_tunnel_raw_roundtrip payload max_frame_size requires
      """

    law cd_tunnel_header_body_roundtrip(payload, max_frame_size),
      requires:
        is_binary(payload) and is_integer(max_frame_size) and max_frame_size >= 0 and
          byte_size(payload) <= max_frame_size and byte_size(payload) <= 65_535,
      ensures:
        (case CDTunnel.encode_raw(payload, max_frame_size) do
           {:ok, <<header_bin::binary-size(10), body_bin::binary>>} ->
             case CDTunnel.decode_header(header_bin, max_frame_size) do
               {:ok, header} -> CDTunnel.decode_body(header, body_bin) === {:ok, payload}
               _ -> false
             end

           _ ->
             false
         end),
      proof: ~LEAN"""
      exact CDTunnelProofs.cd_tunnel_header_body_roundtrip payload max_frame_size requires
      """

    law cd_tunnel_preserves_trailing(payload, trailing, max_frame_size),
      requires:
        is_binary(payload) and is_binary(trailing) and is_integer(max_frame_size) and
          max_frame_size >= 0 and byte_size(payload) <= max_frame_size and
          byte_size(payload) <= 65_535,
      ensures:
        (case CDTunnel.encode_raw(payload, max_frame_size) do
           {:ok, bin} ->
             CDTunnel.take_raw(<<bin::binary, trailing::binary>>, max_frame_size) ===
               {:ok, payload, trailing}

           _ ->
             false
         end),
      proof: ~LEAN"""
      exact CDTunnelProofs.cd_tunnel_preserves_trailing payload trailing max_frame_size requires
      """

    law cd_tunnel_rejects_oversized(payload, max_frame_size),
      requires:
        is_binary(payload) and is_integer(max_frame_size) and max_frame_size >= 0 and
          (byte_size(payload) > max_frame_size or byte_size(payload) > 65_535),
      ensures:
        CDTunnel.encode_raw(payload, max_frame_size) ===
          {:error, Cordial.Error.new(:invalid_frame, :frame_too_large)},
      proof: ~LEAN"""
      exact CDTunnelProofs.cd_tunnel_rejects_oversized payload max_frame_size requires
      """

    law cd_tunnel_rejects_bad_magic(magic, length, max_frame_size),
      requires:
        is_binary(magic) and byte_size(magic) === 8 and magic !== "CDTunnel" and
          is_integer(length) and length >= 0 and length <= 65_535 and
          is_integer(max_frame_size) and max_frame_size >= 0,
      ensures:
        CDTunnel.decode_header(<<magic::binary, length::unsigned-big-16>>, max_frame_size) ===
          {:error, Cordial.Error.new(:invalid_frame, :bad_cdtunnel_magic)},
      proof: ~LEAN"""
      exact CDTunnelProofs.cd_tunnel_rejects_bad_magic magic length max_frame_size requires
      """

    law cd_tunnel_take_raw_fragmentation_and_bounds(a, b, max_frame_size),
      requires:
        is_binary(a) and is_binary(b) and is_integer(max_frame_size) and max_frame_size >= 0,
      ensures:
        (
          combined = CDTunnel.take_raw(<<a::binary, b::binary>>, max_frame_size)

          chunked =
            case CDTunnel.take_raw(a, max_frame_size) do
              {:ok, payload, rest} ->
                {:ok, payload, <<rest::binary, b::binary>>}

              {:more, partial} ->
                CDTunnel.take_raw(<<partial::binary, b::binary>>, max_frame_size)

              {:error, err} ->
                {:error, err}
            end

          retained_bounded =
            case combined do
              {:more, rest} ->
                byte_size(rest) < 10 + max_frame_size and byte_size(rest) < 10 + 65_535

              _ ->
                true
            end

          combined === chunked and retained_bounded
        ),
      proof: ~LEAN"""
      exact CDTunnelProofs.cd_tunnel_take_raw_fragmentation_and_bounds a b max_frame_size requires
      """

    law cd_tunnel_mtu_bounds(answered, requested),
      requires:
        is_integer(answered) and answered >= 1_280 and
          is_integer(requested) and requested >= 1_280,
      ensures:
        (case CDTunnel.negotiate_mtu(answered, requested) do
           {:ok, mtu} ->
             is_integer(mtu) and mtu >= 1_280 and mtu <= answered and mtu <= requested and
               mtu <= 65_535

           _ ->
             false
         end),
      proof: ~LEAN"""
      exact CDTunnelProofs.cd_tunnel_mtu_bounds answered requested requires
      """

    law cd_tunnel_port_bounds(port),
      requires: is_integer(port),
      ensures:
        (case CDTunnel.validate_port(port) do
           {:ok, p} ->
             p === port and port >= 1 and port <= 65_535

           {:error, %Cordial.Error{reason: :tunnel_error, detail: {:invalid_rsd_port, ^port}}} ->
             port < 1 or port > 65_535

           _ ->
             false
         end),
      proof: ~LEAN"""
      exact CDTunnelProofs.cd_tunnel_port_bounds port requires
      """

    law cd_tunnel_netmask_bounds(s1, s2, s3, s4, s5, s6, s7, s8),
      requires:
        is_integer(s1) and is_integer(s2) and is_integer(s3) and is_integer(s4) and
          is_integer(s5) and is_integer(s6) and is_integer(s7) and is_integer(s8),
      ensures:
        (case CDTunnel.netmask_prefix_length({s1, s2, s3, s4, s5, s6, s7, s8}) do
           {:ok, prefix} -> is_integer(prefix) and prefix >= 0 and prefix <= 128
           {:error, %Cordial.Error{reason: :tunnel_error}} -> true
           _ -> false
         end),
      proof: ~LEAN"""
      exact CDTunnelProofs.cd_tunnel_netmask_bounds s1 s2 s3 s4 s5 s6 s7 s8 requires
      """
  end

  laws "IPv6Frame" do
    postlude "postlude/ipv6_frame"
    termination_suffix &Cordial.Wire.IPv6Frame.drain/3, ~LEAN"partial_fixpoint"

    law ipv6_frame_roundtrip(first_byte, tc_fl, tail_hdr, payload, trailing, max_frame_size),
      requires:
        is_integer(first_byte) and first_byte >= 96 and first_byte <= 111 and
          is_binary(tc_fl) and byte_size(tc_fl) === 3 and
          is_binary(tail_hdr) and byte_size(tail_hdr) === 34 and
          is_binary(payload) and byte_size(payload) <= 65_535 and
          is_binary(trailing) and
          is_integer(max_frame_size) and max_frame_size >= 40 + byte_size(payload),
      ensures:
        (
          len = byte_size(payload)

          header_bin =
            <<first_byte::unsigned-8, tc_fl::binary, len::unsigned-big-16, tail_hdr::binary>>

          packet = <<header_bin::binary, payload::binary>>

          header_body_ok =
            case IPv6Frame.decode_header(header_bin, max_frame_size) do
              {:ok, %{payload_length: ^len} = hdr} ->
                IPv6Frame.decode_body(hdr, payload) === {:ok, payload}

              _ ->
                false
            end

          header_body_ok and
            IPv6Frame.decode_raw(packet, max_frame_size) === {:ok, packet} and
            IPv6Frame.take_raw(<<packet::binary, trailing::binary>>, max_frame_size) ===
              {:ok, packet, trailing}
        ),
      proof: ~LEAN"""
      exact IPv6FrameProofs.ipv6_frame_roundtrip first_byte tc_fl tail_hdr payload trailing max_frame_size requires
      """

    law ipv6_frame_rejects_bad_version(first_byte, rest_hdr, max_frame_size),
      requires:
        is_integer(first_byte) and first_byte >= 0 and first_byte <= 255 and
          div(first_byte, 16) !== 6 and
          is_binary(rest_hdr) and byte_size(rest_hdr) === 39 and
          is_integer(max_frame_size) and max_frame_size >= 40,
      ensures:
        (
          version = div(first_byte, 16)

          expected =
            {:error, Cordial.Error.new(:invalid_frame, {:unexpected_ip_version, version})}

          header_bin = <<first_byte::unsigned-8, rest_hdr::binary>>

          IPv6Frame.decode_header(header_bin, max_frame_size) === expected and
            IPv6Frame.take_raw(header_bin, max_frame_size) === expected
        ),
      proof: ~LEAN"""
      exact IPv6FrameProofs.ipv6_frame_rejects_bad_version first_byte rest_hdr max_frame_size requires
      """

    law ipv6_frame_rejects_oversized(first_byte, tc_fl, payload_len, tail_hdr, max_frame_size),
      requires:
        is_integer(first_byte) and first_byte >= 96 and first_byte <= 111 and
          is_binary(tc_fl) and byte_size(tc_fl) === 3 and
          is_integer(payload_len) and payload_len >= 0 and payload_len <= 65_535 and
          is_binary(tail_hdr) and byte_size(tail_hdr) === 34 and
          is_integer(max_frame_size) and max_frame_size >= 40 and
          40 + payload_len > max_frame_size,
      ensures:
        (
          header_bin =
            <<first_byte::unsigned-8, tc_fl::binary, payload_len::unsigned-big-16,
              tail_hdr::binary>>

          expected = {:error, Cordial.Error.new(:invalid_frame, :frame_too_large)}

          IPv6Frame.decode_header(header_bin, max_frame_size) === expected and
            IPv6Frame.take_raw(header_bin, max_frame_size) === expected
        ),
      proof: ~LEAN"""
      exact IPv6FrameProofs.ipv6_frame_rejects_oversized first_byte tc_fl payload_len tail_hdr max_frame_size requires
      """

    law ipv6_feed_total_and_bounded(initial, chunk, max_frame_size),
      requires:
        is_binary(initial) and is_binary(chunk) and is_integer(max_frame_size) and
          max_frame_size >= 40,
      ensures:
        (case IPv6Frame.feed(initial, chunk, max_frame_size) do
           {:ok, packets, rest} ->
             is_list(packets) and is_binary(rest) and byte_size(rest) < max_frame_size

           {:error, packets, %Cordial.Error{reason: :invalid_frame}} ->
             is_list(packets)

           _ ->
             false
         end),
      proof: ~LEAN"""
      exact IPv6FrameProofs.ipv6_feed_total_and_bounded initial chunk max_frame_size requires
      """

    law ipv6_feed_fragmentation_invariance(initial, a, b, max_frame_size),
      requires:
        is_binary(initial) and is_binary(a) and is_binary(b) and
          is_integer(max_frame_size) and max_frame_size >= 40,
      ensures:
        (
          combined = IPv6Frame.feed(initial, <<a::binary, b::binary>>, max_frame_size)

          chunked =
            case IPv6Frame.feed(initial, a, max_frame_size) do
              {:ok, pkts1, rest1} ->
                case IPv6Frame.feed(rest1, b, max_frame_size) do
                  {:ok, pkts2, rest2} -> {:ok, pkts1 ++ pkts2, rest2}
                  {:error, pkts2, err} -> {:error, pkts1 ++ pkts2, err}
                end

              {:error, pkts1, err} ->
                {:error, pkts1, err}
            end

          combined === chunked
        ),
      proof: ~LEAN"""
      exact IPv6FrameProofs.ipv6_feed_fragmentation_invariance initial a b max_frame_size requires
      """

    law ipv6_feed_preserves_valid_prefix(
          first_byte,
          tc_fl,
          tail_hdr,
          payload,
          bad_first_byte,
          bad_tail,
          max_frame_size
        ),
        requires:
          is_integer(first_byte) and first_byte >= 96 and first_byte <= 111 and
            is_binary(tc_fl) and byte_size(tc_fl) === 3 and
            is_binary(tail_hdr) and byte_size(tail_hdr) === 34 and
            is_binary(payload) and byte_size(payload) <= 65_535 and
            is_integer(bad_first_byte) and bad_first_byte >= 0 and bad_first_byte <= 255 and
            div(bad_first_byte, 16) !== 6 and
            is_binary(bad_tail) and
            is_integer(max_frame_size) and max_frame_size >= 40 + byte_size(payload),
        ensures:
          (
            len = byte_size(payload)

            packet =
              <<first_byte::unsigned-8, tc_fl::binary, len::unsigned-big-16, tail_hdr::binary,
                payload::binary>>

            malformed = <<bad_first_byte::unsigned-8, bad_tail::binary>>
            bad_version = div(bad_first_byte, 16)

            IPv6Frame.feed(<<>>, <<packet::binary, malformed::binary>>, max_frame_size) ===
              {:error, [packet],
               Cordial.Error.new(:invalid_frame, {:unexpected_ip_version, bad_version})}
          ),
        proof: ~LEAN"""
        exact IPv6FrameProofs.ipv6_feed_preserves_valid_prefix first_byte tc_fl tail_hdr payload bad_first_byte bad_tail max_frame_size requires
        """
  end

  laws "CDTunnel.Transition" do
    postlude "postlude/cd_tunnel_transition"

    law cd_tunnel_to_ipv6_transition(
          cd_payload,
          first_byte,
          tc_fl,
          tail_hdr,
          ip_payload,
          trailing,
          cd_max,
          ip_max
        ),
        requires:
          is_binary(cd_payload) and is_integer(cd_max) and cd_max >= 0 and
            byte_size(cd_payload) <= cd_max and byte_size(cd_payload) <= 65_535 and
            is_integer(first_byte) and first_byte >= 96 and first_byte <= 111 and
            is_binary(tc_fl) and byte_size(tc_fl) === 3 and
            is_binary(tail_hdr) and byte_size(tail_hdr) === 34 and
            is_binary(ip_payload) and byte_size(ip_payload) <= 65_535 and
            is_binary(trailing) and
            is_integer(ip_max) and ip_max >= 40 + byte_size(ip_payload),
        ensures:
          (
            len = byte_size(ip_payload)

            packet =
              <<first_byte::unsigned-8, tc_fl::binary, len::unsigned-big-16, tail_hdr::binary,
                ip_payload::binary>>

            case CDTunnel.encode_raw(cd_payload, cd_max) do
              {:ok, cd_frame} ->
                case CDTunnel.take_raw(
                       <<cd_frame::binary, packet::binary, trailing::binary>>,
                       cd_max
                     ) do
                  {:ok, ^cd_payload, rest} ->
                    IPv6Frame.take_raw(rest, ip_max) === {:ok, packet, trailing}

                  _ ->
                    false
                end

              _ ->
                false
            end
          ),
        proof: ~LEAN"""
        exact CDTunnelTransitionProofs.cd_tunnel_to_ipv6_transition cd_payload first_byte tc_fl tail_hdr ip_payload trailing cd_max ip_max requires
        """
  end
end
