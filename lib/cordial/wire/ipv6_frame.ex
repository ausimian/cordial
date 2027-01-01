defmodule Cordial.Wire.IPv6Frame do
  @moduledoc """
  Pure incremental framing for raw IPv6 packets carried back-to-back over a
  `CoreDeviceProxy` / `CDTunnel` stream.

  Each IPv6 packet starts with a fixed 40-byte header whose upper 4 bits are
  version `6` and bytes `4..5` hold the 16-bit big-endian payload length. Total
  packet length is `40 + payload_length`.

  Header and payload validation (`decode_header/2` and `decode_body/2`) are
  shared between incremental chunk parsing (`take_raw/2`, `feed/3`) and
  exact-length passive reads. Retained incomplete input returned by `feed/3` is
  always strictly smaller than `max_frame_size`, and complete packets preceding
  a malformed frame are preserved in arrival order.
  """

  alias Cordial.Error

  @header_size 40
  @max_u16 0xFFFF
  @default_max_frame_size @header_size + @max_u16

  @type header :: %{
          payload_length: 0..65_535,
          total_length: 40..65_575
        }

  @doc "Returns the fixed IPv6 base header size (`40` bytes)."
  @spec header_size() :: pos_integer()
  def header_size, do: @header_size

  @doc "Returns the default maximum IPv6 packet size (`65_575` bytes)."
  @spec default_max_frame_size() :: pos_integer()
  def default_max_frame_size, do: @default_max_frame_size

  @doc """
  Validates and decodes an exact 40-byte IPv6 base header before any payload
  bytes are read or allocated.
  """
  @spec decode_header(binary(), non_neg_integer()) :: {:ok, header()} | {:error, Error.t()}
  def decode_header(header, max_frame_size \\ @default_max_frame_size)

  def decode_header(header, max_frame_size)
      when is_binary(header) and is_integer(max_frame_size) and
             max_frame_size >= @header_size do
    size = byte_size(header)

    cond do
      size < @header_size ->
        {:error, Error.new(:invalid_frame, :incomplete_frame)}

      size > @header_size ->
        {:error, Error.new(:invalid_frame, :trailing_bytes)}

      true ->
        <<first_byte::unsigned-8, _tc_fl::binary-size(3), payload_len::unsigned-big-16,
          _rest::binary-size(34)>> = header

        version = div(first_byte, 16)
        total_length = @header_size + payload_len

        cond do
          version != 6 ->
            {:error, Error.new(:invalid_frame, {:unexpected_ip_version, version})}

          total_length > max_frame_size ->
            {:error, Error.new(:invalid_frame, :frame_too_large)}

          true ->
            {:ok, %{payload_length: payload_len, total_length: total_length}}
        end
    end
  end

  def decode_header(_header, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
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
  Attempts to extract one complete raw IPv6 packet from the front of `buffer`.

  Returns `{:ok, packet, rest}`, `{:more, buffer}` when incomplete (with
  `byte_size(buffer) < max_frame_size`), or `{:error, %Cordial.Error{}}` if the
  version nibble is not `6` or the packet exceeds `max_frame_size`.
  """
  @spec take_raw(binary(), non_neg_integer()) ::
          {:ok, binary(), binary()} | {:more, binary()} | {:error, Error.t()}
  def take_raw(buffer, max_frame_size \\ @default_max_frame_size)

  def take_raw(buffer, max_frame_size)
      when is_binary(buffer) and is_integer(max_frame_size) and
             max_frame_size >= @header_size do
    size = byte_size(buffer)

    cond do
      size == 0 ->
        {:more, buffer}

      size < @header_size ->
        check_partial_header(buffer, size, max_frame_size)

      true ->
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
      {:ok, header} -> take_packet(buffer, rest, header)
      {:error, _} = err -> err
    end
  end

  defp take_packet(buffer, rest, %{payload_length: payload_len, total_length: total_size}) do
    if byte_size(rest) < payload_len do
      {:more, buffer}
    else
      <<packet::binary-size(total_size), remaining::binary>> = buffer
      {:ok, packet, remaining}
    end
  end

  defp check_partial_header(buffer, size, max_frame_size) do
    <<first_byte::unsigned-8, _rest::binary>> = buffer
    version = div(first_byte, 16)

    if version != 6 do
      {:error, Error.new(:invalid_frame, {:unexpected_ip_version, version})}
    else
      check_partial_length(buffer, size, max_frame_size)
    end
  end

  defp check_partial_length(buffer, size, max_frame_size) when size >= 6 do
    <<_prefix::binary-size(4), payload_len::unsigned-big-16, _rest::binary>> = buffer

    if @header_size + payload_len > max_frame_size do
      {:error, Error.new(:invalid_frame, :frame_too_large)}
    else
      {:more, buffer}
    end
  end

  defp check_partial_length(buffer, _size, _max_frame_size) do
    {:more, buffer}
  end

  @doc """
  Validates that `packet` is a single complete raw IPv6 packet within
  `max_frame_size` (no trailing bytes).
  """
  @spec decode_raw(binary(), non_neg_integer()) :: {:ok, binary()} | {:error, Error.t()}
  def decode_raw(packet, max_frame_size \\ @default_max_frame_size)

  def decode_raw(packet, max_frame_size)
      when is_binary(packet) and is_integer(max_frame_size) and
             max_frame_size >= @header_size do
    case take_raw(packet, max_frame_size) do
      {:ok, exact, <<>>} -> {:ok, exact}
      {:ok, _exact, _trailing} -> {:error, Error.new(:invalid_frame, :trailing_bytes)}
      {:more, _buf} -> {:error, Error.new(:invalid_frame, :incomplete_frame)}
      {:error, _} = err -> err
    end
  end

  def decode_raw(_packet, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Appends `chunk` to `buffer` and extracts all complete raw IPv6 packets in
  arrival order.

  Returns `{:ok, packets, rest}` when no framing error occurs (with
  `byte_size(rest) < max_frame_size`), or `{:error, prefix_packets, error}`
  when a later packet header is invalid or exceeds `max_frame_size`, preserving
  any complete packets extracted before the error in arrival order.
  """
  @spec feed(binary(), binary(), non_neg_integer()) ::
          {:ok, [binary()], binary()} | {:error, [binary()], Error.t()}
  def feed(buffer, chunk, max_frame_size \\ @default_max_frame_size)

  def feed(buffer, chunk, max_frame_size)
      when is_binary(buffer) and is_binary(chunk) and is_integer(max_frame_size) and
             max_frame_size >= @header_size do
    combined = <<buffer::binary, chunk::binary>>

    case drain(combined, max_frame_size, []) do
      {:ok, rev_packets, rest} -> {:ok, :lists.reverse(rev_packets), rest}
      {:error, rev_packets, err} -> {:error, :lists.reverse(rev_packets), err}
    end
  end

  def feed(_buffer, _chunk, _max_frame_size) do
    {:error, [], Error.new(:invalid_frame, :invalid_input)}
  end

  defp drain(data, max_frame_size, acc) do
    case take_raw(data, max_frame_size) do
      {:ok, packet, rest} -> drain(rest, max_frame_size, [packet | acc])
      {:more, rest} -> {:ok, acc, rest}
      {:error, err} -> {:error, acc, err}
    end
  end
end
