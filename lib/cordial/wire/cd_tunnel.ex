defmodule Cordial.Wire.CDTunnel do
  @moduledoc """
  Pure framing and handshake message encoding/decoding for Apple's `CDTunnel`
  protocol used by `CoreDeviceProxy` (iOS 17.4+) and `RemotePairing` tunnels.

  Wire format:

      <<"CDTunnel", payload_length::unsigned-big-16, json::binary-size(payload_length)>>

  The default requested MTU is `65_535`, the largest value `CoreDeviceProxy`
  accepts, so the device chooses the tunnel MTU. iOS 27.2 answers with at most
  `16_000` and closes the connection without replying to a larger request.

  Header and payload validation (`decode_header/2`, `decode_body/2`, and
  `decode_handshake_body/3`) are shared between incremental parsing
  (`take_raw/2`, `take_handshake_response/3`) and exact-length passive reads.
  Incremental helpers preserve any bytes arriving after the handshake frame so
  coalesced IPv6 packets can be passed directly to `Cordial.Wire.IPv6Frame`.
  """

  alias Cordial.Error

  @magic "CDTunnel"
  @magic_size byte_size(@magic)
  @header_size @magic_size + 2
  @max_u16 0xFFFF
  @min_ipv6_mtu 1_280
  @max_mtu 65_535
  @default_mtu @max_mtu

  @type header :: %{payload_length: 0..65_535}

  @type handshake_params :: %{
          client_address: :inet.ip6_address(),
          prefix_length: 0..128,
          mtu: pos_integer(),
          server_address: :inet.ip6_address(),
          server_rsd_port: 1..65_535
        }

  @doc "Returns the 8-byte `CDTunnel` magic header (`\"CDTunnel\"`)."
  @spec magic() :: binary()
  def magic, do: @magic

  @doc "Returns the 10-byte `CDTunnel` frame header size (8-byte magic + 2-byte BE length)."
  @spec header_size() :: pos_integer()
  def header_size, do: @header_size

  @doc "Returns the default maximum `CDTunnel` payload size (`65_535` bytes)."
  @spec default_max_frame_size() :: pos_integer()
  def default_max_frame_size, do: @max_u16

  @doc "Returns the default `CoreDeviceProxy` requested MTU (`65_535`)."
  @spec default_mtu() :: pos_integer()
  def default_mtu, do: @default_mtu

  @doc "Returns the minimum supported IPv6 tunnel MTU (`1_280`)."
  @spec min_mtu() :: pos_integer()
  def min_mtu, do: @min_ipv6_mtu

  @doc "Returns the maximum supported IPv6 tunnel MTU (`65_535`)."
  @spec max_mtu() :: pos_integer()
  def max_mtu, do: @max_mtu

  @doc """
  Wraps a raw payload binary with the `CDTunnel` magic and 2-byte big-endian
  payload length.
  """
  @spec encode_raw(binary(), non_neg_integer()) :: {:ok, binary()} | {:error, Error.t()}
  def encode_raw(payload, max_frame_size \\ @max_u16)

  def encode_raw(payload, max_frame_size)
      when is_binary(payload) and is_integer(max_frame_size) and max_frame_size >= 0 do
    size = byte_size(payload)

    if size > max_frame_size or size > @max_u16 do
      {:error, Error.new(:invalid_frame, :frame_too_large)}
    else
      {:ok, <<@magic, size::unsigned-big-16, payload::binary>>}
    end
  end

  def encode_raw(_payload, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Validates and decodes an exact 10-byte `CDTunnel` frame header before any
  body bytes are read or allocated.
  """
  @spec decode_header(binary(), non_neg_integer()) :: {:ok, header()} | {:error, Error.t()}
  def decode_header(header, max_frame_size \\ @max_u16)

  def decode_header(header, max_frame_size)
      when is_binary(header) and is_integer(max_frame_size) and max_frame_size >= 0 do
    size = byte_size(header)

    cond do
      size < @header_size ->
        {:error, Error.new(:invalid_frame, :incomplete_frame)}

      size > @header_size ->
        {:error, Error.new(:invalid_frame, :trailing_bytes)}

      true ->
        <<magic::binary-size(8), payload_length::unsigned-big-16>> = header
        validate_header(magic, payload_length, max_frame_size)
    end
  end

  def decode_header(_header, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  defp validate_header(magic, payload_length, max_frame_size) do
    cond do
      magic != @magic ->
        {:error, Error.new(:invalid_frame, :bad_cdtunnel_magic)}

      payload_length > max_frame_size ->
        {:error, Error.new(:invalid_frame, :frame_too_large)}

      true ->
        {:ok, %{payload_length: payload_length}}
    end
  end

  @doc """
  Validates that `body` matches the `payload_length` from a header returned by
  `decode_header/2`.
  """
  @spec decode_body(header(), binary()) :: {:ok, binary()} | {:error, Error.t()}
  def decode_body(%{payload_length: payload_length}, body)
      when is_integer(payload_length) and payload_length >= 0 and payload_length <= @max_u16 and
             is_binary(body) do
    actual_size = byte_size(body)

    cond do
      actual_size < payload_length ->
        {:error, Error.new(:invalid_frame, :incomplete_frame)}

      actual_size > payload_length ->
        {:error, Error.new(:invalid_frame, :trailing_bytes)}

      true ->
        {:ok, body}
    end
  end

  def decode_body(_header, _body) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Attempts to extract one `CDTunnel` payload from the front of `buffer`,
  returning `{:ok, payload, rest}` with any trailing bytes preserved untouched.
  """
  @spec take_raw(binary(), non_neg_integer()) ::
          {:ok, binary(), binary()} | {:more, binary()} | {:error, Error.t()}
  def take_raw(buffer, max_frame_size \\ @max_u16)

  def take_raw(buffer, max_frame_size)
      when is_binary(buffer) and is_integer(max_frame_size) and max_frame_size >= 0 do
    if byte_size(buffer) < @header_size do
      check_partial_magic(buffer)
    else
      take_complete_header(buffer, max_frame_size)
    end
  end

  def take_raw(_buffer, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  defp take_complete_header(
         <<header_bin::binary-size(@header_size), rest::binary>> = buffer,
         max_frame_size
       ) do
    case decode_header(header_bin, max_frame_size) do
      {:ok, header} -> take_body(buffer, rest, header)
      {:error, _} = err -> err
    end
  end

  defp take_body(buffer, rest, %{payload_length: payload_length} = header) do
    if byte_size(rest) < payload_length do
      {:more, buffer}
    else
      <<body::binary-size(payload_length), remaining::binary>> = rest

      case decode_body(header, body) do
        {:ok, payload} -> {:ok, payload, remaining}
        {:error, _} = err -> err
      end
    end
  end

  @doc """
  Decodes an exact `CDTunnel` frame (no trailing bytes permitted).
  """
  @spec decode_raw(binary(), non_neg_integer()) :: {:ok, binary()} | {:error, Error.t()}
  def decode_raw(binary, max_frame_size \\ @max_u16)

  def decode_raw(binary, max_frame_size)
      when is_binary(binary) and is_integer(max_frame_size) and max_frame_size >= 0 do
    case take_raw(binary, max_frame_size) do
      {:ok, payload, <<>>} -> {:ok, payload}
      {:ok, _payload, _trailing} -> {:error, Error.new(:invalid_frame, :trailing_bytes)}
      {:more, _buf} -> {:error, Error.new(:invalid_frame, :incomplete_frame)}
      {:error, _} = err -> err
    end
  end

  def decode_raw(_binary, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Validates and caps a negotiated tunnel MTU against `requested_mtu` and the
  supported MTU bounds (`#{@min_ipv6_mtu}..#{@max_mtu}`).
  """
  @spec negotiate_mtu(term(), term()) :: {:ok, pos_integer()} | {:error, Error.t()}
  def negotiate_mtu(answered_mtu, requested_mtu \\ @default_mtu)

  def negotiate_mtu(answered, requested)
      when is_integer(answered) and answered >= @min_ipv6_mtu and
             is_integer(requested) and requested >= @min_ipv6_mtu do
    limit = if requested < @max_mtu, do: requested, else: @max_mtu
    mtu = if answered < limit, do: answered, else: limit
    {:ok, mtu}
  end

  def negotiate_mtu(_answered, requested)
      when not is_integer(requested) or requested < @min_ipv6_mtu do
    {:error, Error.new(:tunnel_error, {:invalid_mtu, requested})}
  end

  def negotiate_mtu(answered, _requested) do
    {:error, Error.new(:tunnel_error, {:invalid_mtu, answered})}
  end

  @doc """
  Validates a nonzero RSD TCP port number (`1..65_535`).
  """
  @spec validate_port(term()) :: {:ok, 1..65_535} | {:error, Error.t()}
  def validate_port(port) when is_integer(port) and port >= 1 and port <= @max_u16 do
    {:ok, port}
  end

  def validate_port(other) do
    {:error, Error.new(:tunnel_error, {:invalid_rsd_port, other})}
  end

  @doc """
  Computes the prefix length (`0..128`) for a parsed 8-tuple IPv6 netmask.

  Rejects non-contiguous bitmasks (any `1` bit following a `0` bit) and
  malformed tuples with `{:error, %Cordial.Error{reason: :tunnel_error, detail: {:invalid_netmask, mask}}}`.
  """
  @spec netmask_prefix_length(:inet.ip6_address() | term()) ::
          {:ok, 0..128} | {:error, Error.t()}
  def netmask_prefix_length({s1, s2, s3, s4, s5, s6, s7, s8} = mask) do
    case scan_netmask_segments([s1, s2, s3, s4, s5, s6, s7, s8], true, 0) do
      {:ok, prefix} -> {:ok, prefix}
      :error -> {:error, Error.new(:tunnel_error, {:invalid_netmask, mask})}
    end
  end

  def netmask_prefix_length(other) do
    {:error, Error.new(:tunnel_error, {:invalid_netmask, other})}
  end

  @doc """
  Encodes a `clientHandshakeRequest` `CDTunnel` frame for `mtu` (default `65_535`).
  """
  @spec encode_handshake_request(pos_integer()) :: {:ok, binary()} | {:error, Error.t()}
  def encode_handshake_request(mtu \\ @default_mtu)

  def encode_handshake_request(mtu)
      when is_integer(mtu) and mtu >= @min_ipv6_mtu and mtu <= @max_mtu do
    json = JSON.encode!(%{"type" => "clientHandshakeRequest", "mtu" => mtu})
    encode_raw(json)
  end

  def encode_handshake_request(mtu) do
    {:error, Error.new(:tunnel_error, {:invalid_mtu, mtu})}
  end

  @doc """
  Decodes a `CDTunnel` `serverHandshakeResponse` JSON payload (without the
  10-byte `CDTunnel` frame header) into validated tunnel parameters.

  The negotiated MTU is capped at `requested_mtu` and at `#{@max_mtu}`.
  """
  @spec decode_handshake_payload(binary(), pos_integer()) ::
          {:ok, handshake_params()} | {:error, Error.t()}
  def decode_handshake_payload(json, requested_mtu \\ @default_mtu)

  def decode_handshake_payload(json, requested_mtu)
      when is_binary(json) and is_integer(requested_mtu) and requested_mtu >= @min_ipv6_mtu do
    case JSON.decode(json) do
      {:ok, %{"type" => "serverHandshakeResponse"} = body} ->
        parse_handshake_params(body, requested_mtu)

      {:ok, %{"type" => other_type}} ->
        {:error, Error.new(:tunnel_error, {:unexpected_handshake_type, other_type})}

      {:ok, _other} ->
        {:error, Error.new(:tunnel_error, :unexpected_handshake_response)}

      {:error, reason} ->
        {:error, Error.new(:invalid_frame, {:invalid_tunnel_json, reason})}
    end
  end

  def decode_handshake_payload(json, requested_mtu) when is_binary(json) do
    {:error, Error.new(:tunnel_error, {:invalid_mtu, requested_mtu})}
  end

  def decode_handshake_payload(_json, _requested_mtu) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Validates a received handshake body against a header from `decode_header/2`
  and decodes the `serverHandshakeResponse` parameters.

  Intended for exact-length passive socket reads so header and payload
  validation stays identical to `take_handshake_response/3`.
  """
  @spec decode_handshake_body(header(), binary(), pos_integer()) ::
          {:ok, handshake_params()} | {:error, Error.t()}
  def decode_handshake_body(header, body, requested_mtu \\ @default_mtu) do
    with {:ok, payload} <- decode_body(header, body) do
      decode_handshake_payload(payload, requested_mtu)
    end
  end

  @doc """
  Incrementally extracts and validates a `CDTunnel` `serverHandshakeResponse`
  frame from `buffer`, preserving any trailing bytes (such as coalesced IPv6
  packets) in `{:ok, params, rest}`.
  """
  @spec take_handshake_response(binary(), pos_integer(), non_neg_integer()) ::
          {:ok, handshake_params(), binary()} | {:more, binary()} | {:error, Error.t()}
  def take_handshake_response(
        buffer,
        requested_mtu \\ @default_mtu,
        max_frame_size \\ @max_u16
      )

  def take_handshake_response(buffer, requested_mtu, max_frame_size)
      when is_binary(buffer) and is_integer(requested_mtu) and requested_mtu >= @min_ipv6_mtu and
             is_integer(max_frame_size) and max_frame_size >= 0 do
    with {:ok, payload, rest} <- take_raw(buffer, max_frame_size),
         {:ok, params} <- decode_handshake_payload(payload, requested_mtu) do
      {:ok, params, rest}
    end
  end

  def take_handshake_response(buffer, requested_mtu, max_frame_size)
      when is_binary(buffer) and is_integer(max_frame_size) and max_frame_size >= 0 do
    {:error, Error.new(:tunnel_error, {:invalid_mtu, requested_mtu})}
  end

  def take_handshake_response(_buffer, _requested_mtu, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Decodes an exact `CDTunnel` `serverHandshakeResponse` frame (header + JSON,
  no trailing bytes permitted).
  """
  @spec decode_handshake_response(binary(), pos_integer(), non_neg_integer()) ::
          {:ok, handshake_params()} | {:error, Error.t()}
  def decode_handshake_response(
        frame,
        requested_mtu \\ @default_mtu,
        max_frame_size \\ @max_u16
      )

  def decode_handshake_response(frame, requested_mtu, max_frame_size)
      when is_binary(frame) and is_integer(requested_mtu) and requested_mtu >= @min_ipv6_mtu and
             is_integer(max_frame_size) and max_frame_size >= 0 do
    with {:ok, payload} <- decode_raw(frame, max_frame_size) do
      decode_handshake_payload(payload, requested_mtu)
    end
  end

  def decode_handshake_response(frame, requested_mtu, max_frame_size)
      when is_binary(frame) and is_integer(max_frame_size) and max_frame_size >= 0 do
    {:error, Error.new(:tunnel_error, {:invalid_mtu, requested_mtu})}
  end

  def decode_handshake_response(_frame, _requested_mtu, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Parses an IPv6 netmask string (such as `\"ffff:ffff:ffff:ffff::\"`) into a
  contiguous prefix length in `0..128`.
  """
  @spec parse_netmask(String.t() | term()) :: {:ok, 0..128} | {:error, Error.t()}
  def parse_netmask(netmask) when is_binary(netmask) do
    with {:ok, mask} <- parse_ipv6(netmask, :invalid_netmask),
         {:ok, prefix} <- netmask_prefix_length(mask) do
      {:ok, prefix}
    else
      {:error, _} -> {:error, Error.new(:tunnel_error, {:invalid_netmask, netmask})}
    end
  end

  def parse_netmask(other) do
    {:error, Error.new(:tunnel_error, {:invalid_netmask, other})}
  end

  # ---------------------------------------------------------------------------
  # Helpers
  # ---------------------------------------------------------------------------

  defp check_partial_magic(buffer) do
    size = byte_size(buffer)
    prefix_len = if size < @magic_size, do: size, else: @magic_size

    if binary_part(buffer, 0, prefix_len) == binary_part(@magic, 0, prefix_len) do
      {:more, buffer}
    else
      {:error, Error.new(:invalid_frame, :bad_cdtunnel_magic)}
    end
  end

  defp parse_handshake_params(
         %{
           "clientParameters" => %{
             "address" => client_addr_str,
             "netmask" => netmask_str,
             "mtu" => answered_mtu
           },
           "serverAddress" => server_addr_str,
           "serverRSDPort" => rsd_port
         },
         requested_mtu
       ) do
    with {:ok, client_address} <- parse_ipv6(client_addr_str, :invalid_client_address),
         {:ok, prefix_length} <- parse_netmask(netmask_str),
         {:ok, mtu} <- negotiate_mtu(answered_mtu, requested_mtu),
         {:ok, server_address} <- parse_ipv6(server_addr_str, :invalid_server_address),
         {:ok, port} <- validate_port(rsd_port) do
      {:ok,
       %{
         client_address: client_address,
         prefix_length: prefix_length,
         mtu: mtu,
         server_address: server_address,
         server_rsd_port: port
       }}
    end
  end

  defp parse_handshake_params(_other, _requested_mtu) do
    {:error, Error.new(:tunnel_error, :incomplete_tunnel_params)}
  end

  defp parse_ipv6(str, tag) when is_binary(str) and byte_size(str) > 0 do
    if String.valid?(str) and :binary.match(str, [<<0>>, "%"]) == :nomatch do
      case :inet.parse_ipv6strict_address(String.to_charlist(str)) do
        {:ok, ip} when tuple_size(ip) == 8 -> {:ok, ip}
        {:error, _} -> {:error, Error.new(:tunnel_error, {tag, str})}
      end
    else
      {:error, Error.new(:tunnel_error, {tag, str})}
    end
  end

  defp parse_ipv6(other, tag) do
    {:error, Error.new(:tunnel_error, {tag, other})}
  end

  defp scan_netmask_segments([], _ones?, acc), do: {:ok, acc}

  defp scan_netmask_segments([0xFFFF | rest], true, acc) do
    scan_netmask_segments(rest, true, acc + 16)
  end

  defp scan_netmask_segments([seg | rest], true, acc) do
    case partial_segment_ones(seg) do
      {:ok, ones} -> scan_netmask_segments(rest, false, acc + ones)
      :error -> :error
    end
  end

  defp scan_netmask_segments([0 | rest], false, acc) do
    scan_netmask_segments(rest, false, acc)
  end

  defp scan_netmask_segments([_seg | _rest], false, _acc), do: :error

  defp partial_segment_ones(0x0000), do: {:ok, 0}
  defp partial_segment_ones(0x8000), do: {:ok, 1}
  defp partial_segment_ones(0xC000), do: {:ok, 2}
  defp partial_segment_ones(0xE000), do: {:ok, 3}
  defp partial_segment_ones(0xF000), do: {:ok, 4}
  defp partial_segment_ones(0xF800), do: {:ok, 5}
  defp partial_segment_ones(0xFC00), do: {:ok, 6}
  defp partial_segment_ones(0xFE00), do: {:ok, 7}
  defp partial_segment_ones(0xFF00), do: {:ok, 8}
  defp partial_segment_ones(0xFF80), do: {:ok, 9}
  defp partial_segment_ones(0xFFC0), do: {:ok, 10}
  defp partial_segment_ones(0xFFE0), do: {:ok, 11}
  defp partial_segment_ones(0xFFF0), do: {:ok, 12}
  defp partial_segment_ones(0xFFF8), do: {:ok, 13}
  defp partial_segment_ones(0xFFFC), do: {:ok, 14}
  defp partial_segment_ones(0xFFFE), do: {:ok, 15}
  defp partial_segment_ones(_other), do: :error
end
