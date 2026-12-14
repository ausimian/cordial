defmodule Cordial.Wire.NullFrame do
  @moduledoc """
  Pure NUL-byte (`0x00`) delimited framing used by `com.apple.syslog_relay`.
  """

  alias Cordial.Error

  @default_max_frame_size 1024 * 1024

  @doc """
  Encodes a single NUL-delimited frame. Rejects payloads containing `0x00` bytes
  or exceeding `max_frame_size`.
  """
  @spec encode_raw(binary(), non_neg_integer()) :: {:ok, binary()} | {:error, Error.t()}
  def encode_raw(payload, max_frame_size \\ @default_max_frame_size)

  def encode_raw(payload, max_frame_size)
      when is_binary(payload) and is_integer(max_frame_size) and max_frame_size >= 0 do
    case find_null(payload, 0, max_frame_size) do
      :more -> {:ok, <<payload::binary, 0>>}
      {:found, _idx} -> {:error, Error.new(:invalid_frame, :embedded_null)}
      :too_large -> {:error, Error.new(:invalid_frame, :frame_too_large)}
    end
  end

  def encode_raw(_payload, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Attempts to extract one NUL-terminated frame from the front of `buffer`.
  """
  @spec take_raw(binary(), non_neg_integer()) ::
          {:ok, binary(), binary()} | {:more, binary()} | {:error, Error.t()}
  def take_raw(buffer, max_frame_size \\ @default_max_frame_size)

  def take_raw(buffer, max_frame_size)
      when is_binary(buffer) and is_integer(max_frame_size) and max_frame_size >= 0 do
    case find_null(buffer, 0, max_frame_size) do
      {:found, idx} ->
        <<frame::binary-size(idx), 0, remaining::binary>> = buffer
        {:ok, frame, remaining}

      :more ->
        {:more, buffer}

      :too_large ->
        {:error, Error.new(:invalid_frame, :frame_too_large)}
    end
  end

  def take_raw(_buffer, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  defp find_null(<<0, _rest::binary>>, idx, _max), do: {:found, idx}

  defp find_null(<<_byte, rest::binary>>, idx, max) when idx < max do
    find_null(rest, idx + 1, max)
  end

  defp find_null(<<_byte, _rest::binary>>, _idx, _max), do: :too_large
  defp find_null(<<>>, _idx, _max), do: :more
end
