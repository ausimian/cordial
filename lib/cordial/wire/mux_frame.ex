defmodule Cordial.Wire.MuxFrame do
  @moduledoc """
  Pure framing for the `usbmuxd` binary protocol (16-byte little-endian header
  followed by a plist payload) and `htons` 16-bit port byte-swapping.
  """

  alias Cordial.Error

  @header_size 16
  @version_plist 1
  @message_plist 8
  @default_max_frame_size 16 * 1024 * 1024
  @max_u32 0xFFFF_FFFF

  @type raw_frame ::
          {version :: non_neg_integer(), message :: non_neg_integer(), tag :: non_neg_integer(),
           payload :: binary()}

  @type plist_frame :: %{
          tag: non_neg_integer(),
          payload: term()
        }

  @doc """
  Returns the 16-byte `usbmuxd` header size.
  """
  @spec header_size() :: pos_integer()
  def header_size, do: @header_size

  @doc """
  Returns the `usbmuxd` plist protocol version (`1`).
  """
  @spec version_plist() :: pos_integer()
  def version_plist, do: @version_plist

  @doc """
  Returns the `usbmuxd` plist message type (`8`).
  """
  @spec message_plist() :: pos_integer()
  def message_plist, do: @message_plist

  @doc """
  Byte-swaps a 16-bit TCP port number (`htons` / `ntohs`) as required by
  `usbmuxd`'s `Connect` `PortNumber` field.
  """
  @spec swap16(0..65_535) :: 0..65_535
  def swap16(port) when is_integer(port) and port >= 0 and port <= 65_535 do
    div(port, 256) + rem(port, 256) * 256
  end

  @doc """
  Maps a `usbmuxd` `Result` `Number` to `:ok` or an error reason atom/tuple.
  """
  @spec result_reason(integer()) :: :ok | atom() | {:code, integer()}
  def result_reason(0), do: :ok
  def result_reason(1), do: :bad_command
  def result_reason(2), do: :bad_device
  def result_reason(3), do: :connection_refused
  def result_reason(5), do: :bad_version
  def result_reason(code) when is_integer(code), do: {:code, code}

  @doc """
  Encodes a raw `usbmuxd` frame with a 16-byte little-endian header.
  """
  @spec encode_raw(
          non_neg_integer(),
          non_neg_integer(),
          non_neg_integer(),
          binary(),
          non_neg_integer()
        ) :: {:ok, binary()} | {:error, Error.t()}
  def encode_raw(version, message, tag, payload, max_frame_size \\ @default_max_frame_size)

  def encode_raw(version, message, tag, payload, max_frame_size)
      when is_integer(version) and version >= 0 and version <= @max_u32 and
             is_integer(message) and message >= 0 and message <= @max_u32 and
             is_integer(tag) and tag >= 0 and tag <= @max_u32 and
             is_binary(payload) and
             is_integer(max_frame_size) and max_frame_size >= @header_size do
    total_size = @header_size + byte_size(payload)

    if total_size > max_frame_size or total_size > @max_u32 do
      {:error, Error.new(:invalid_frame, :frame_too_large)}
    else
      {:ok,
       <<total_size::unsigned-little-32, version::unsigned-little-32, message::unsigned-little-32,
         tag::unsigned-little-32, payload::binary>>}
    end
  end

  def encode_raw(_version, _message, _tag, _payload, max_frame_size)
      when not is_integer(max_frame_size) or max_frame_size < @header_size do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  def encode_raw(_version, _message, _tag, _payload, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_header)}
  end

  @doc """
  Decodes an exact raw `usbmuxd` frame (no trailing bytes permitted).
  """
  @spec decode_raw(binary(), non_neg_integer()) :: {:ok, raw_frame()} | {:error, Error.t()}
  def decode_raw(binary, max_frame_size \\ @default_max_frame_size)

  def decode_raw(binary, max_frame_size)
      when is_binary(binary) and is_integer(max_frame_size) and max_frame_size >= @header_size do
    case take_raw(binary, max_frame_size) do
      {:ok, frame, <<>>} -> {:ok, frame}
      {:ok, _frame, _trailing} -> {:error, Error.new(:invalid_frame, :trailing_bytes)}
      {:more, _buf} -> {:error, Error.new(:invalid_frame, :incomplete_frame)}
      {:error, _} = error -> error
    end
  end

  def decode_raw(_binary, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Attempts to extract one raw `usbmuxd` frame from the front of `buffer`.
  """
  @spec take_raw(binary(), non_neg_integer()) ::
          {:ok, raw_frame(), binary()} | {:more, binary()} | {:error, Error.t()}
  def take_raw(buffer, max_frame_size \\ @default_max_frame_size)

  def take_raw(buffer, max_frame_size)
      when is_binary(buffer) and is_integer(max_frame_size) and max_frame_size >= @header_size do
    if byte_size(buffer) < @header_size do
      {:more, buffer}
    else
      <<size::unsigned-little-32, version::unsigned-little-32, message::unsigned-little-32,
        tag::unsigned-little-32, rest::binary>> = buffer

      cond do
        size < @header_size ->
          {:error, Error.new(:invalid_frame, :size_too_small)}

        size > max_frame_size ->
          {:error, Error.new(:invalid_frame, :frame_too_large)}

        true ->
          payload_size = size - @header_size

          if byte_size(rest) < payload_size do
            {:more, buffer}
          else
            <<payload::binary-size(payload_size), remaining::binary>> = rest
            {:ok, {version, message, tag, payload}, remaining}
          end
      end
    end
  end

  def take_raw(_buffer, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Encodes an Elixir term as an XML plist wrapped in a `usbmuxd` plist frame.
  """
  @spec encode_plist(non_neg_integer(), term(), non_neg_integer()) ::
          {:ok, binary()} | {:error, Error.t()}
  def encode_plist(tag, term, max_frame_size \\ @default_max_frame_size)

  def encode_plist(tag, term, max_frame_size)
      when is_integer(max_frame_size) and max_frame_size >= @header_size do
    case Pealist.encode_xml(term) do
      {:ok, xml} -> encode_raw(@version_plist, @message_plist, tag, xml, max_frame_size)
      {:error, reason} -> {:error, Error.new(:invalid_frame, {:plist_encode, reason})}
    end
  end

  def encode_plist(_tag, _term, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Decodes an exact `usbmuxd` plist frame into `%{tag: tag, payload: term}`.
  """
  @spec decode_plist(binary(), non_neg_integer()) :: {:ok, plist_frame()} | {:error, Error.t()}
  def decode_plist(binary, max_frame_size \\ @default_max_frame_size) do
    case decode_raw(binary, max_frame_size) do
      {:ok, raw} -> decode_raw_plist(raw)
      {:error, _} = error -> error
    end
  end

  @doc """
  Decodes the plist payload of an already-extracted `raw_frame()`.
  """
  @spec decode_raw_plist(raw_frame()) :: {:ok, plist_frame()} | {:error, Error.t()}
  def decode_raw_plist({@version_plist, @message_plist, tag, payload}) when is_binary(payload) do
    case Pealist.decode(payload) do
      {:ok, decoded} -> {:ok, %{tag: tag, payload: decoded}}
      {:error, reason} -> {:error, Error.new(:invalid_frame, {:plist_decode, reason})}
    end
  end

  def decode_raw_plist({version, message, _tag, _payload}) do
    {:error, Error.new(:invalid_frame, {:unexpected_mux_header, version, message})}
  end
end
