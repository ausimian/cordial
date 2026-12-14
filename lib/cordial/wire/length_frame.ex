defmodule Cordial.Wire.LengthFrame do
  @moduledoc """
  Pure 4-byte big-endian length-prefixed framing used by `lockdownd` and most
  Apple device services.
  """

  alias Cordial.Error

  @header_size 4
  @default_max_frame_size 16 * 1024 * 1024
  @max_u32 0xFFFF_FFFF

  @doc """
  Encodes a raw binary payload with a 4-byte unsigned big-endian length prefix.
  """
  @spec encode_raw(binary(), non_neg_integer()) :: {:ok, binary()} | {:error, Error.t()}
  def encode_raw(payload, max_frame_size \\ @default_max_frame_size)

  def encode_raw(payload, max_frame_size)
      when is_binary(payload) and is_integer(max_frame_size) and max_frame_size >= 0 do
    size = byte_size(payload)

    if size > max_frame_size or size > @max_u32 do
      {:error, Error.new(:invalid_frame, :frame_too_large)}
    else
      {:ok, <<size::unsigned-big-32, payload::binary>>}
    end
  end

  def encode_raw(_payload, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Decodes an exact length-prefixed raw payload (no trailing bytes permitted).
  """
  @spec decode_raw(binary(), non_neg_integer()) :: {:ok, binary()} | {:error, Error.t()}
  def decode_raw(binary, max_frame_size \\ @default_max_frame_size)

  def decode_raw(binary, max_frame_size)
      when is_binary(binary) and is_integer(max_frame_size) and max_frame_size >= 0 do
    case take_raw(binary, max_frame_size) do
      {:ok, payload, <<>>} -> {:ok, payload}
      {:ok, _payload, _trailing} -> {:error, Error.new(:invalid_frame, :trailing_bytes)}
      {:more, _buf} -> {:error, Error.new(:invalid_frame, :incomplete_frame)}
      {:error, _} = error -> error
    end
  end

  def decode_raw(_binary, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Attempts to extract one 4-byte length-prefixed payload from the front of `buffer`.
  """
  @spec take_raw(binary(), non_neg_integer()) ::
          {:ok, binary(), binary()} | {:more, binary()} | {:error, Error.t()}
  def take_raw(buffer, max_frame_size \\ @default_max_frame_size)

  def take_raw(buffer, max_frame_size)
      when is_binary(buffer) and is_integer(max_frame_size) and max_frame_size >= 0 do
    if byte_size(buffer) < @header_size do
      {:more, buffer}
    else
      <<size::unsigned-big-32, rest::binary>> = buffer

      cond do
        size > max_frame_size ->
          {:error, Error.new(:invalid_frame, :frame_too_large)}

        byte_size(rest) < size ->
          {:more, buffer}

        true ->
          <<payload::binary-size(size), remaining::binary>> = rest
          {:ok, payload, remaining}
      end
    end
  end

  def take_raw(_buffer, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Encodes a plist term (`:xml` by default, or `:binary`) with a 4-byte BE length prefix.
  """
  @spec encode_plist(term(), Pealist.format()) :: {:ok, binary()} | {:error, Error.t()}
  def encode_plist(term, format \\ :xml) do
    case Pealist.encode(format, term) do
      {:ok, bytes} -> encode_raw(bytes)
      {:error, reason} -> {:error, Error.new(:invalid_frame, {:plist_encode, reason})}
    end
  end

  @doc """
  Decodes an exact 4-byte length-prefixed plist frame.
  """
  @spec decode_plist(binary(), non_neg_integer()) :: {:ok, term()} | {:error, Error.t()}
  def decode_plist(binary, max_frame_size \\ @default_max_frame_size) do
    case decode_raw(binary, max_frame_size) do
      {:ok, payload} -> decode_raw_plist(payload)
      {:error, _} = error -> error
    end
  end

  @doc """
  Decodes a raw plist payload extracted from a length-prefixed frame.
  """
  @spec decode_raw_plist(binary()) :: {:ok, term()} | {:error, Error.t()}
  def decode_raw_plist(payload) when is_binary(payload) do
    case Pealist.decode(payload) do
      {:ok, decoded} -> {:ok, decoded}
      {:error, reason} -> {:error, Error.new(:invalid_frame, {:plist_decode, reason})}
    end
  end
end
