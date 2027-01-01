defmodule Cordial.Wire.XPC do
  @moduledoc """
  Pure Apple RemoteXPC wrapper framing and XPC v5 binary object
  serialization/deserialization.

  A RemoteXPC message consists of a 24-byte little-endian wrapper header
  followed by an optional body:

      <<0x29B00B92::little-32, flags::little-32, body_len::little-unsigned-64,
        msg_id::little-unsigned-64, body::binary-size(body_len)>>

  When `body_len > 0`, `body` begins with an 8-byte XPC v5 object header
  (`0x42133742` magic + `0x00000005` version) followed by the serialized XPC
  object. Both `XPC_ARRAY` (`0x0000E000`) and `XPC_DICTIONARY` (`0x0000F000`)
  encode a 4-byte byte length that includes their 4-byte element count field;
  decoding validates that declared container byte lengths match the exact
  encoded contents and element counts.

  ## Value representation

    * `nil` ↔ `XPC_NULL` (`0x00001000`)
    * `true` / `false` ↔ `XPC_BOOL` (`0x00002000`)
    * `integer()` ↔ `XPC_INT64` (`0x00003000`)
    * `{:unsigned, non_neg_integer()}` ↔ `XPC_UINT64` (`0x00004000`)
    * `float()` ↔ `XPC_DOUBLE` (`0x00005000`)
    * `{:date, integer()}` ↔ `XPC_DATE` (`0x00007000`, nanoseconds since Unix epoch)
    * `{:data, binary()}` ↔ `XPC_DATA` (`0x00008000`)
    * `String.t()` ↔ `XPC_STRING` (`0x00009000`, NUL-free)
    * `{:uuid, <<_::128>>}` ↔ `XPC_UUID` (`0x0000A000`)
    * `list()` ↔ `XPC_ARRAY` (`0x0000E000`)
    * `%{String.t() => term()}` ↔ `XPC_DICTIONARY` (`0x0000F000`)
    * `{:file_transfer, non_neg_integer(), term()}` ↔ `XPC_FILE_TRANSFER` (`0x0001A000`)

  ## Verified subset (Lynx)

  Lean 4 laws in `laws/http2_xpc_laws_test.exs` symbolically verify:

    * Round-trip encoding and decoding of header-only control messages
      (`body: nil`), empty-dictionary handshake control messages (`body: %{}`),
      and scalar/binary XPC v5 object types (`XPC_NULL`, `XPC_BOOL`,
      `XPC_INT64`, `XPC_UINT64`, `XPC_DATE`, `XPC_UUID`, and 4-byte padded
      `XPC_DATA`), preserving signed/unsigned integer and wire-type distinctions.
    * Bounds and malformed-input rejection: incomplete wrapper headers and
      bodies (`{:more, buffer}`), bad wrapper magic, oversized wrapper bodies
      and objects (`:frame_too_large`), trailing bytes after an XPC object
      (`:trailing_xpc_data`), invalid container byte lengths
      (`:invalid_xpc_container_length`), and nesting-depth bounds
      (`:xpc_max_depth`).
  """

  import Bitwise, only: [band: 2, bor: 2]

  alias Cordial.Error

  @wrapper_magic 0x29B0_0B92
  @object_magic 0x4213_3742
  @object_version 0x0000_0005
  @header_size 24
  @object_header_size 8
  @default_max_body_size 16 * 1024 * 1024
  @default_max_depth 64

  @max_u32 0xFFFF_FFFF
  @max_u64 0xFFFF_FFFF_FFFF_FFFF
  @min_i64 -0x8000_0000_0000_0000
  @max_i64 0x7FFF_FFFF_FFFF_FFFF

  @flag_always_set 0x0000_0001
  @flag_ping 0x0000_0002
  @flag_data 0x0000_0100
  @flag_file_open 0x0000_0200
  @flag_wanting_reply 0x0001_0000
  @flag_reply 0x0002_0000
  @flag_file_tx_stream_request 0x0010_0000
  @flag_file_tx_stream_response 0x0020_0000
  @flag_init_handshake 0x0040_0000

  @xpc_null 0x0000_1000
  @xpc_bool 0x0000_2000
  @xpc_i64 0x0000_3000
  @xpc_u64 0x0000_4000
  @xpc_double 0x0000_5000
  @xpc_date 0x0000_7000
  @xpc_data 0x0000_8000
  @xpc_string 0x0000_9000
  @xpc_uuid 0x0000_A000
  @xpc_array 0x0000_E000
  @xpc_dict 0x0000_F000
  @xpc_file_transfer 0x0001_A000

  @type flag ::
          :always_set
          | :ping
          | :data
          | :file_open
          | :wanting_reply
          | :reply
          | :file_tx_stream_request
          | :file_tx_stream_response
          | :init_handshake
          | non_neg_integer()

  @type message :: %{
          id: non_neg_integer(),
          flags: non_neg_integer(),
          body: term()
        }

  @doc "Returns the 24-byte RemoteXPC wrapper header size."
  @spec header_size() :: pos_integer()
  def header_size, do: @header_size

  @doc "Returns the 8-byte XPC v5 object header size."
  @spec object_header_size() :: pos_integer()
  def object_header_size, do: @object_header_size

  @doc "Returns the default maximum XPC body size in bytes (`16_777_216`)."
  @spec default_max_body_size() :: pos_integer()
  def default_max_body_size, do: @default_max_body_size

  @doc "Returns the default maximum XPC container nesting depth (`64`)."
  @spec default_max_depth() :: pos_integer()
  def default_max_depth, do: @default_max_depth

  @doc "Encodes a list of symbolic or 32-bit integer flag bits into a 32-bit bitmask."
  @spec encode_flags([flag()] | non_neg_integer()) :: non_neg_integer()
  def encode_flags(flags) when is_integer(flags) and flags >= 0 and flags <= @max_u32, do: flags

  def encode_flags(flags) when is_list(flags) do
    case reduce_flags(flags, 0) do
      {:ok, bits} -> bits
      {:error, err} -> raise err
    end
  end

  @doc "Returns `true` if `flag` is set in `message` or flag bitmask."
  @spec flag?(message() | non_neg_integer(), flag()) :: boolean()
  def flag?(%{flags: flags}, flag), do: flag?(flags, flag)

  def flag?(flags, flag) when is_integer(flags) and flags >= 0 do
    case flag_bit(flag) do
      {:ok, bit} -> band(flags, bit) == bit and bit != 0
      :error -> false
    end
  end

  @doc """
  Encodes a RemoteXPC message (`body` may be `nil`, a map, or any XPC value).

  When `flags` is a list, `:always_set` is added automatically and `:data` is
  added only when `body` is a non-empty map (or non-map XPC value). Empty maps
  (`%{}`) intentionally omit `:data`, matching Apple's RemoteXPC init handshake.
  """
  @spec encode_message(
          term(),
          non_neg_integer(),
          [flag()] | non_neg_integer(),
          non_neg_integer()
        ) :: {:ok, binary()} | {:error, Error.t()}
  def encode_message(
        body,
        msg_id \\ 0,
        flags \\ [],
        max_body_size \\ @default_max_body_size
      )

  def encode_message(body, msg_id, flags, max_body_size)
      when is_integer(msg_id) and msg_id >= 0 and msg_id <= @max_u64 and
             (is_list(flags) or is_integer(flags)) and
             is_integer(max_body_size) and max_body_size >= 0 do
    with {:ok, flag_bits} <- resolve_flags(body, flags) do
      encode_wrapper(body, msg_id, flag_bits, max_body_size)
    end
  end

  def encode_message(_body, _msg_id, _flags, _max_body_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  defp encode_wrapper(nil, msg_id, flag_bits, _max_body_size) do
    {:ok,
     <<@wrapper_magic::unsigned-little-32, flag_bits::unsigned-little-32, 0::unsigned-little-64,
       msg_id::unsigned-little-64>>}
  end

  defp encode_wrapper(value, msg_id, flag_bits, max_body_size) do
    with {:ok, payload} <- encode_object(value, max_body_size, @default_max_depth) do
      body_len = byte_size(payload)

      {:ok,
       <<@wrapper_magic::unsigned-little-32, flag_bits::unsigned-little-32,
         body_len::unsigned-little-64, msg_id::unsigned-little-64, payload::binary>>}
    end
  end

  @doc """
  Attempts to extract and decode one complete RemoteXPC message from the front
  of `buffer`.

  Returns `{:ok, %{id: id, flags: flags, body: body}, rest}`, `{:more, buffer}`
  when incomplete, or `{:error, %Cordial.Error{}}` on invalid magic, oversized
  body, or malformed XPC payload. Header-only messages decode with `body: nil`.
  """
  @spec take_message(binary(), non_neg_integer()) ::
          {:ok, message(), binary()} | {:more, binary()} | {:error, Error.t()}
  def take_message(buffer, max_body_size \\ @default_max_body_size)

  def take_message(buffer, max_body_size)
      when is_binary(buffer) and is_integer(max_body_size) and max_body_size >= 0 do
    if byte_size(buffer) < @header_size do
      {:more, buffer}
    else
      take_wrapper_message(buffer, max_body_size)
    end
  end

  def take_message(_buffer, _max_body_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Decodes an exact RemoteXPC message (no trailing bytes permitted).
  """
  @spec decode_message(binary(), non_neg_integer()) :: {:ok, message()} | {:error, Error.t()}
  def decode_message(binary, max_body_size \\ @default_max_body_size)

  def decode_message(binary, max_body_size)
      when is_binary(binary) and is_integer(max_body_size) and max_body_size >= 0 do
    case take_message(binary, max_body_size) do
      {:ok, msg, <<>>} -> {:ok, msg}
      {:ok, _msg, _trailing} -> {:error, Error.new(:invalid_frame, :trailing_bytes)}
      {:more, _buf} -> {:error, Error.new(:invalid_frame, :incomplete_frame)}
      {:error, _} = error -> error
    end
  end

  def decode_message(_binary, _max_body_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Appends `chunk` to `buffer` and extracts all complete RemoteXPC messages in
  arrival order.

  Returns `{:ok, messages, rest}` when no framing error occurs, or
  `{:error, prefix_messages, error}` when a later message is malformed or
  exceeds `max_body_size`, preserving any complete messages extracted before
  the error in arrival order.
  """
  @spec feed(binary(), binary(), non_neg_integer()) ::
          {:ok, [message()], binary()} | {:error, [message()], Error.t()}
  def feed(buffer, chunk, max_body_size \\ @default_max_body_size)

  def feed(buffer, chunk, max_body_size)
      when is_binary(buffer) and is_binary(chunk) and is_integer(max_body_size) and
             max_body_size >= 0 do
    combined = <<buffer::binary, chunk::binary>>

    case drain(combined, max_body_size, []) do
      {:ok, rev_msgs, rest} -> {:ok, :lists.reverse(rev_msgs), rest}
      {:error, rev_msgs, err} -> {:error, :lists.reverse(rev_msgs), err}
    end
  end

  def feed(_buffer, _chunk, _max_body_size) do
    {:error, [], Error.new(:invalid_frame, :invalid_input)}
  end

  defp drain(data, max_body_size, acc) do
    case take_message(data, max_body_size) do
      {:ok, msg, rest} -> drain(rest, max_body_size, [msg | acc])
      {:more, rest} -> {:ok, acc, rest}
      {:error, err} -> {:error, acc, err}
    end
  end

  defp take_wrapper_message(
         <<@wrapper_magic::unsigned-little-32, flags::unsigned-little-32,
           body_len::unsigned-little-64, msg_id::unsigned-little-64, rest::binary>> = buffer,
         max_body_size
       ) do
    cond do
      body_len > max_body_size ->
        {:error, Error.new(:invalid_frame, :frame_too_large)}

      body_len > 0 and body_len < @object_header_size ->
        {:error, Error.new(:invalid_frame, :incomplete_xpc_body)}

      byte_size(rest) < body_len ->
        {:more, buffer}

      true ->
        decode_wrapper_body(flags, msg_id, body_len, rest, max_body_size)
    end
  end

  defp take_wrapper_message(_other, _max_body_size) do
    {:error, Error.new(:invalid_frame, :invalid_xpc_header)}
  end

  defp decode_wrapper_body(flags, msg_id, 0, rest, _max_body_size) do
    {:ok, %{id: msg_id, flags: flags, body: nil}, rest}
  end

  defp decode_wrapper_body(flags, msg_id, body_len, rest, max_body_size) do
    <<body_bin::binary-size(body_len), remaining::binary>> = rest

    with {:ok, decoded} <- decode_object(body_bin, max_body_size, @default_max_depth) do
      {:ok, %{id: msg_id, flags: flags, body: decoded}, remaining}
    end
  end

  @doc """
  Encodes an Elixir term as an XPC v5 binary object (including the 8-byte
  `0x42133742` / `0x00000005` object header), enforcing `max_body_size` and
  `max_depth`.
  """
  @spec encode_object(term(), non_neg_integer(), non_neg_integer()) ::
          {:ok, binary()} | {:error, Error.t()}
  def encode_object(
        value,
        max_body_size \\ @default_max_body_size,
        max_depth \\ @default_max_depth
      )

  def encode_object(value, max_body_size, max_depth)
      when is_integer(max_body_size) and max_body_size >= 0 and
             is_integer(max_depth) and max_depth >= 0 do
    with {:ok, encoded} <- encode_value(value, 0, max_depth) do
      total_len = @object_header_size + byte_size(encoded)

      if total_len > max_body_size do
        {:error, Error.new(:invalid_frame, :frame_too_large)}
      else
        {:ok,
         <<@object_magic::unsigned-little-32, @object_version::unsigned-little-32,
           encoded::binary>>}
      end
    end
  end

  def encode_object(_value, _max_body_size, _max_depth) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Decodes an XPC v5 binary object (including the 8-byte `0x42133742` /
  `0x00000005` object header), enforcing `max_body_size`, `max_depth`,
  container byte lengths, and rejecting trailing bytes.
  """
  @spec decode_object(binary(), non_neg_integer(), non_neg_integer()) ::
          {:ok, term()} | {:error, Error.t()}
  def decode_object(
        binary,
        max_body_size \\ @default_max_body_size,
        max_depth \\ @default_max_depth
      )

  def decode_object(binary, max_body_size, max_depth)
      when is_binary(binary) and is_integer(max_body_size) and max_body_size >= 0 and
             is_integer(max_depth) and max_depth >= 0 do
    size = byte_size(binary)

    cond do
      size > max_body_size ->
        {:error, Error.new(:invalid_frame, :frame_too_large)}

      size < @object_header_size ->
        {:error, Error.new(:invalid_frame, :incomplete_xpc_body)}

      true ->
        decode_object_header(binary, max_depth)
    end
  end

  def decode_object(_other, _max_body_size, _max_depth) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  defp decode_object_header(
         <<@object_magic::unsigned-little-32, @object_version::unsigned-little-32, rest::binary>>,
         max_depth
       ) do
    case decode_value(rest, 0, max_depth) do
      {:ok, value, <<>>} -> {:ok, value}
      {:ok, _value, _trailing} -> {:error, Error.new(:invalid_frame, :trailing_xpc_data)}
      {:error, _} = err -> err
    end
  end

  defp decode_object_header(_other, _max_depth) do
    {:error, Error.new(:invalid_frame, :invalid_xpc_body)}
  end

  # ---------------------------------------------------------------------------
  # Flag helpers
  # ---------------------------------------------------------------------------

  defp resolve_flags(_body, flags) when is_integer(flags) and flags >= 0 and flags <= @max_u32 do
    {:ok, flags}
  end

  defp resolve_flags(_body, flags) when is_integer(flags) do
    {:error, Error.new(:invalid_frame, :invalid_xpc_flags)}
  end

  defp resolve_flags(body, flags) when is_list(flags) do
    base =
      if data_payload?(body) do
        bor(@flag_always_set, @flag_data)
      else
        @flag_always_set
      end

    with {:ok, extra} <- reduce_flags(flags, 0) do
      {:ok, bor(base, extra)}
    end
  end

  defp data_payload?(nil), do: false
  defp data_payload?(body) when is_map(body), do: map_size(body) > 0
  defp data_payload?(_other), do: true

  defp reduce_flags([], acc), do: {:ok, acc}

  defp reduce_flags([flag | rest], acc) do
    case flag_bit(flag) do
      {:ok, bit} -> reduce_flags(rest, bor(acc, bit))
      :error -> {:error, Error.new(:invalid_frame, :invalid_xpc_flags)}
    end
  end

  defp flag_bit(:always_set), do: {:ok, @flag_always_set}
  defp flag_bit(:ping), do: {:ok, @flag_ping}
  defp flag_bit(:data), do: {:ok, @flag_data}
  defp flag_bit(:file_open), do: {:ok, @flag_file_open}
  defp flag_bit(:wanting_reply), do: {:ok, @flag_wanting_reply}
  defp flag_bit(:reply), do: {:ok, @flag_reply}
  defp flag_bit(:file_tx_stream_request), do: {:ok, @flag_file_tx_stream_request}
  defp flag_bit(:file_tx_stream_response), do: {:ok, @flag_file_tx_stream_response}
  defp flag_bit(:init_handshake), do: {:ok, @flag_init_handshake}
  defp flag_bit(n) when is_integer(n) and n >= 0 and n <= @max_u32, do: {:ok, n}
  defp flag_bit(_other), do: :error

  # ---------------------------------------------------------------------------
  # XPC object encoder
  # ---------------------------------------------------------------------------

  defp encode_value(_value, depth, max_depth) when depth > max_depth do
    {:error, Error.new(:invalid_frame, :xpc_max_depth)}
  end

  defp encode_value(nil, _depth, _max_depth), do: {:ok, <<@xpc_null::unsigned-little-32>>}

  defp encode_value(true, _depth, _max_depth),
    do: {:ok, <<@xpc_bool::unsigned-little-32, 1, 0, 0, 0>>}

  defp encode_value(false, _depth, _max_depth),
    do: {:ok, <<@xpc_bool::unsigned-little-32, 0, 0, 0, 0>>}

  defp encode_value({:unsigned, n}, _depth, _max_depth)
       when is_integer(n) and n >= 0 and n <= @max_u64 do
    {:ok, <<@xpc_u64::unsigned-little-32, n::unsigned-little-64>>}
  end

  defp encode_value({:unsigned, _n}, _depth, _max_depth) do
    {:error, Error.new(:invalid_frame, :xpc_integer_out_of_range)}
  end

  defp encode_value(n, _depth, _max_depth)
       when is_integer(n) and n >= @min_i64 and n <= @max_i64 do
    {:ok, <<@xpc_i64::unsigned-little-32, n::signed-little-64>>}
  end

  defp encode_value(n, _depth, _max_depth) when is_integer(n) do
    {:error, Error.new(:invalid_frame, :xpc_integer_out_of_range)}
  end

  defp encode_value(f, _depth, _max_depth) when is_float(f) do
    {:ok, <<@xpc_double::unsigned-little-32, f::float-little-64>>}
  end

  defp encode_value({:date, ns}, _depth, _max_depth)
       when is_integer(ns) and ns >= @min_i64 and ns <= @max_i64 do
    {:ok, <<@xpc_date::unsigned-little-32, ns::signed-little-64>>}
  end

  defp encode_value({:date, _ns}, _depth, _max_depth) do
    {:error, Error.new(:invalid_frame, :xpc_integer_out_of_range)}
  end

  defp encode_value({:data, bin}, _depth, _max_depth) when is_binary(bin) do
    len = byte_size(bin)

    if len > @max_u32 do
      {:error, Error.new(:invalid_frame, :frame_too_large)}
    else
      pad = zero_pad(padding(len))

      {:ok, <<@xpc_data::unsigned-little-32, len::unsigned-little-32, bin::binary, pad::binary>>}
    end
  end

  defp encode_value(str, _depth, _max_depth) when is_binary(str) do
    encode_string(str)
  end

  defp encode_value({:uuid, <<_::binary-size(16)>> = uuid}, _depth, _max_depth) do
    {:ok, <<@xpc_uuid::unsigned-little-32, uuid::binary>>}
  end

  defp encode_value({:file_transfer, msg_id, inner}, depth, max_depth)
       when is_integer(msg_id) and msg_id >= 0 and msg_id <= @max_u64 do
    with {:ok, encoded_inner} <- encode_value(inner, depth + 1, max_depth) do
      {:ok,
       <<@xpc_file_transfer::unsigned-little-32, msg_id::unsigned-little-64,
         encoded_inner::binary>>}
    end
  end

  defp encode_value(list, depth, max_depth) when is_list(list) do
    encode_array(list, depth + 1, max_depth, 0, <<>>)
  end

  defp encode_value(map, depth, max_depth) when is_map(map) and not is_struct(map) do
    encode_dict(Map.to_list(map), depth + 1, max_depth, 0, <<>>)
  end

  defp encode_value(other, _depth, _max_depth) do
    {:error, Error.new(:invalid_frame, {:unsupported_xpc_value, other})}
  end

  defp encode_string(str) do
    len = byte_size(str) + 1

    cond do
      len > @max_u32 ->
        {:error, Error.new(:invalid_frame, :frame_too_large)}

      find_null(str, 0) != :not_found ->
        {:error, Error.new(:invalid_frame, :invalid_xpc_string)}

      true ->
        pad = zero_pad(padding(len))

        {:ok,
         <<@xpc_string::unsigned-little-32, len::unsigned-little-32, str::binary, 0, pad::binary>>}
    end
  end

  defp encode_array([], _depth, _max_depth, count, acc) do
    byte_len = 4 + byte_size(acc)

    if byte_len > @max_u32 or count > @max_u32 do
      {:error, Error.new(:invalid_frame, :frame_too_large)}
    else
      {:ok,
       <<@xpc_array::unsigned-little-32, byte_len::unsigned-little-32, count::unsigned-little-32,
         acc::binary>>}
    end
  end

  defp encode_array([item | rest], depth, max_depth, count, acc) do
    with {:ok, encoded} <- encode_value(item, depth, max_depth) do
      encode_array(rest, depth, max_depth, count + 1, <<acc::binary, encoded::binary>>)
    end
  end

  defp encode_dict([], _depth, _max_depth, count, acc) do
    byte_len = 4 + byte_size(acc)

    if byte_len > @max_u32 or count > @max_u32 do
      {:error, Error.new(:invalid_frame, :frame_too_large)}
    else
      {:ok,
       <<@xpc_dict::unsigned-little-32, byte_len::unsigned-little-32, count::unsigned-little-32,
         acc::binary>>}
    end
  end

  defp encode_dict([{key, val} | rest], depth, max_depth, count, acc) when is_binary(key) do
    with {:ok, encoded_key} <- encode_key(key),
         {:ok, encoded_val} <- encode_value(val, depth, max_depth) do
      encode_dict(
        rest,
        depth,
        max_depth,
        count + 1,
        <<acc::binary, encoded_key::binary, encoded_val::binary>>
      )
    end
  end

  defp encode_dict([{key, _val} | _rest], _depth, _max_depth, _count, _acc) do
    {:error, Error.new(:invalid_frame, {:invalid_xpc_key, key})}
  end

  defp encode_key(key) do
    if find_null(key, 0) == :not_found do
      len = byte_size(key) + 1
      pad = zero_pad(padding(len))
      {:ok, <<key::binary, 0, pad::binary>>}
    else
      {:error, Error.new(:invalid_frame, {:invalid_xpc_key, key})}
    end
  end

  # ---------------------------------------------------------------------------
  # XPC object decoder
  # ---------------------------------------------------------------------------

  defp decode_value(_bin, depth, max_depth) when depth > max_depth do
    {:error, Error.new(:invalid_frame, :xpc_max_depth)}
  end

  defp decode_value(<<type::unsigned-little-32, rest::binary>>, depth, max_depth) do
    decode_by_type(type, rest, depth, max_depth)
  end

  defp decode_value(_truncated, _depth, _max_depth) do
    {:error, Error.new(:invalid_frame, :truncated_xpc)}
  end

  defp decode_by_type(@xpc_null, rest, _depth, _max_depth), do: {:ok, nil, rest}
  defp decode_by_type(@xpc_bool, rest, _depth, _max_depth), do: decode_bool(rest)
  defp decode_by_type(@xpc_i64, rest, _depth, _max_depth), do: decode_i64(rest)
  defp decode_by_type(@xpc_u64, rest, _depth, _max_depth), do: decode_u64(rest)
  defp decode_by_type(@xpc_double, rest, _depth, _max_depth), do: decode_double(rest)
  defp decode_by_type(@xpc_date, rest, _depth, _max_depth), do: decode_date(rest)
  defp decode_by_type(@xpc_data, rest, _depth, _max_depth), do: decode_data(rest)
  defp decode_by_type(@xpc_string, rest, _depth, _max_depth), do: decode_string_field(rest)
  defp decode_by_type(@xpc_uuid, rest, _depth, _max_depth), do: decode_uuid(rest)

  defp decode_by_type(@xpc_array, rest, depth, max_depth),
    do: decode_array_field(rest, depth, max_depth)

  defp decode_by_type(@xpc_dict, rest, depth, max_depth),
    do: decode_dict_field(rest, depth, max_depth)

  defp decode_by_type(@xpc_file_transfer, rest, depth, max_depth),
    do: decode_file_transfer(rest, depth, max_depth)

  defp decode_by_type(type, _rest, _depth, _max_depth),
    do: {:error, Error.new(:invalid_frame, {:unsupported_xpc_type, type})}

  defp decode_bool(<<1, 0, 0, 0, rest::binary>>), do: {:ok, true, rest}
  defp decode_bool(<<0, 0, 0, 0, rest::binary>>), do: {:ok, false, rest}

  defp decode_bool(<<_::binary-size(4), _rest::binary>>),
    do: {:error, Error.new(:invalid_frame, :malformed_xpc_bool)}

  defp decode_bool(_short), do: {:error, Error.new(:invalid_frame, :truncated_xpc)}

  defp decode_i64(<<n::signed-little-64, rest::binary>>), do: {:ok, n, rest}
  defp decode_i64(_short), do: {:error, Error.new(:invalid_frame, :truncated_xpc)}

  defp decode_u64(<<n::unsigned-little-64, rest::binary>>), do: {:ok, {:unsigned, n}, rest}
  defp decode_u64(_short), do: {:error, Error.new(:invalid_frame, :truncated_xpc)}

  defp decode_double(<<raw::binary-size(8), rest::binary>>) do
    case raw do
      <<f::float-little-64>> -> {:ok, f, rest}
      _non_finite -> {:error, Error.new(:invalid_frame, :non_finite_xpc_double)}
    end
  end

  defp decode_double(_short), do: {:error, Error.new(:invalid_frame, :truncated_xpc)}

  defp decode_date(<<ns::signed-little-64, rest::binary>>), do: {:ok, {:date, ns}, rest}
  defp decode_date(_short), do: {:error, Error.new(:invalid_frame, :truncated_xpc)}

  defp decode_data(<<len::unsigned-little-32, rest::binary>>) do
    pad = padding(len)
    needed = len + pad

    if byte_size(rest) >= needed do
      <<data::binary-size(len), _pad::binary-size(pad), tail::binary>> = rest
      {:ok, {:data, data}, tail}
    else
      {:error, Error.new(:invalid_frame, :truncated_xpc)}
    end
  end

  defp decode_data(_short), do: {:error, Error.new(:invalid_frame, :truncated_xpc)}

  defp decode_string_field(<<len::unsigned-little-32, rest::binary>>),
    do: decode_string(len, rest)

  defp decode_string_field(_short), do: {:error, Error.new(:invalid_frame, :truncated_xpc)}

  defp decode_uuid(<<uuid::binary-size(16), rest::binary>>), do: {:ok, {:uuid, uuid}, rest}
  defp decode_uuid(_short), do: {:error, Error.new(:invalid_frame, :truncated_xpc)}

  defp decode_array_field(
         <<byte_len::unsigned-little-32, count::unsigned-little-32, rest::binary>>,
         depth,
         max_depth
       ) do
    with {:ok, container_bin, after_array} <- slice_container(byte_len, count, 4, rest) do
      finish_container(decode_array(count, container_bin, depth + 1, max_depth, []), after_array)
    end
  end

  defp decode_array_field(_short, _depth, _max_depth),
    do: {:error, Error.new(:invalid_frame, :truncated_xpc)}

  defp decode_dict_field(
         <<byte_len::unsigned-little-32, count::unsigned-little-32, rest::binary>>,
         depth,
         max_depth
       ) do
    with {:ok, container_bin, after_dict} <- slice_container(byte_len, count, 8, rest) do
      finish_container(decode_dict(count, container_bin, depth + 1, max_depth, %{}), after_dict)
    end
  end

  defp decode_dict_field(_short, _depth, _max_depth),
    do: {:error, Error.new(:invalid_frame, :truncated_xpc)}

  defp decode_file_transfer(<<msg_id::unsigned-little-64, rest::binary>>, depth, max_depth) do
    with {:ok, inner, tail} <- decode_value(rest, depth + 1, max_depth) do
      {:ok, {:file_transfer, msg_id, inner}, tail}
    end
  end

  defp decode_file_transfer(_short, _depth, _max_depth),
    do: {:error, Error.new(:invalid_frame, :truncated_xpc)}

  defp decode_string(0, _rest) do
    {:error, Error.new(:invalid_frame, :malformed_xpc_string)}
  end

  defp decode_string(len, rest) do
    pad = padding(len)
    needed = len + pad

    if byte_size(rest) >= needed do
      decode_nul_terminated(rest, len - 1, pad)
    else
      {:error, Error.new(:invalid_frame, :truncated_xpc)}
    end
  end

  defp decode_nul_terminated(rest, str_len, pad) do
    case rest do
      <<str::binary-size(str_len), 0, _pad::binary-size(pad), tail::binary>> ->
        check_nul_free_string(str, tail)

      _missing_nul ->
        {:error, Error.new(:invalid_frame, :malformed_xpc_string)}
    end
  end

  defp check_nul_free_string(str, tail) do
    if find_null(str, 0) == :not_found do
      {:ok, str, tail}
    else
      {:error, Error.new(:invalid_frame, :malformed_xpc_string)}
    end
  end

  defp slice_container(byte_len, count, min_item_bytes, rest) do
    cond do
      byte_len < 4 or rem(byte_len, 4) != 0 ->
        {:error, Error.new(:invalid_frame, :invalid_xpc_container_length)}

      byte_size(rest) < byte_len - 4 ->
        {:error, Error.new(:invalid_frame, :truncated_xpc)}

      count * min_item_bytes > byte_len - 4 ->
        {:error, Error.new(:invalid_frame, :inconsistent_xpc_container)}

      true ->
        payload_len = byte_len - 4
        <<container_bin::binary-size(payload_len), after_container::binary>> = rest
        {:ok, container_bin, after_container}
    end
  end

  defp finish_container({:ok, value, <<>>}, after_container), do: {:ok, value, after_container}

  defp finish_container({:ok, _value, _trailing}, _after_container),
    do: {:error, Error.new(:invalid_frame, :inconsistent_xpc_container)}

  defp finish_container({:error, %Error{detail: :truncated_xpc}}, _after_container),
    do: {:error, Error.new(:invalid_frame, :inconsistent_xpc_container)}

  defp finish_container({:error, _} = err, _after_container), do: err

  defp decode_array(0, rest, _depth, _max_depth, rev_acc),
    do: {:ok, :lists.reverse(rev_acc), rest}

  defp decode_array(n, bin, depth, max_depth, rev_acc) do
    with {:ok, value, rest} <- decode_value(bin, depth, max_depth) do
      decode_array(n - 1, rest, depth, max_depth, [value | rev_acc])
    end
  end

  defp decode_dict(0, rest, _depth, _max_depth, acc), do: {:ok, acc, rest}

  defp decode_dict(n, bin, depth, max_depth, acc) do
    with {:ok, key, after_key} <- decode_key(bin),
         :ok <- check_unique_key(acc, key),
         {:ok, value, rest} <- decode_value(after_key, depth, max_depth) do
      decode_dict(n - 1, rest, depth, max_depth, Map.put(acc, key, value))
    end
  end

  defp check_unique_key(acc, key) do
    if Map.has_key?(acc, key) do
      {:error, Error.new(:invalid_frame, {:duplicate_xpc_key, key})}
    else
      :ok
    end
  end

  defp decode_key(bin) do
    case find_null(bin, 0) do
      {:found, idx} ->
        len = idx + 1
        pad = padding(len)

        if byte_size(bin) >= len + pad do
          <<key::binary-size(idx), 0, _pad::binary-size(pad), tail::binary>> = bin
          {:ok, key, tail}
        else
          {:error, Error.new(:invalid_frame, :truncated_xpc)}
        end

      :not_found ->
        {:error, Error.new(:invalid_frame, :invalid_xpc_key)}
    end
  end

  defp find_null(<<0, _rest::binary>>, idx), do: {:found, idx}
  defp find_null(<<_byte, rest::binary>>, idx), do: find_null(rest, idx + 1)
  defp find_null(<<>>, _idx), do: :not_found

  defp padding(len) do
    case rem(len, 4) do
      0 -> 0
      r -> 4 - r
    end
  end

  defp zero_pad(0), do: <<>>
  defp zero_pad(1), do: <<0>>
  defp zero_pad(2), do: <<0, 0>>
  defp zero_pad(3), do: <<0, 0, 0>>
end
