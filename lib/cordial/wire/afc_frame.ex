defmodule Cordial.Wire.AFCFrame do
  @moduledoc """
  Pure framing and payload codecs for the Apple File Conduit (`com.apple.afc`)
  binary protocol.

  Each AFC packet begins with a 40-byte little-endian header:

    * `magic` (8 bytes) — `"CFA6LPAA"`
    * `entire_length` (`u64le`) — total packet byte size (`this_length + byte_size(data_payload)`)
    * `this_length` (`u64le`) — header + header-payload byte size (`40 + byte_size(header_payload)`)
    * `packet_num` (`u64le`) — request/response correlation identifier
    * `operation` (`u64le`) — AFC opcode

  Preserving the `header_payload` (`this_length - 40`) vs `data_payload`
  (`entire_length - this_length`) split matches `afcd`'s wire layout and keeps
  future write operations (`OP_FILE_WRITE`) drop-in compatible. `OP_DATA` frames
  strictly require `this_length == 40` (`header_payload == <<>>`).
  """

  alias Cordial.Error

  @magic "CFA6LPAA"
  @header_size 40
  @default_max_frame_size 16 * 1024 * 1024
  @max_u64 0xFFFF_FFFF_FFFF_FFFF

  # Read-only v1 AFC opcodes
  @op_status 0x01
  @op_data 0x02
  @op_read_dir 0x03
  @op_get_file_info 0x0A
  @op_file_open 0x0D
  @op_file_open_res 0x0E
  @op_file_read 0x0F
  @op_file_close 0x14

  # Open modes
  @mode_rdonly 1

  @type header :: %{
          entire_length: non_neg_integer(),
          this_length: non_neg_integer(),
          packet_num: non_neg_integer(),
          operation: non_neg_integer()
        }

  @type t :: %__MODULE__{
          operation: non_neg_integer(),
          packet_num: non_neg_integer(),
          header_payload: binary(),
          data_payload: binary()
        }

  defstruct operation: 0,
            packet_num: 0,
            header_payload: <<>>,
            data_payload: <<>>

  @doc """
  Returns the 40-byte AFC packet header size.
  """
  @spec header_size() :: pos_integer()
  def header_size, do: @header_size

  @doc """
  Returns the 8-byte AFC packet magic (`"CFA6LPAA"`).
  """
  @spec magic() :: binary()
  def magic, do: @magic

  @doc "AFC `OP_STATUS` (`0x01`) opcode."
  @spec op_status() :: pos_integer()
  def op_status, do: @op_status

  @doc "AFC `OP_DATA` (`0x02`) opcode."
  @spec op_data() :: pos_integer()
  def op_data, do: @op_data

  @doc "AFC `OP_READ_DIR` (`0x03`) opcode."
  @spec op_read_dir() :: pos_integer()
  def op_read_dir, do: @op_read_dir

  @doc "AFC `OP_GET_FILE_INFO` (`0x0A`) opcode."
  @spec op_get_file_info() :: pos_integer()
  def op_get_file_info, do: @op_get_file_info

  @doc "AFC `OP_FILE_OPEN` (`0x0D`) opcode."
  @spec op_file_open() :: pos_integer()
  def op_file_open, do: @op_file_open

  @doc "AFC `OP_FILE_OPEN_RES` (`0x0E`) opcode."
  @spec op_file_open_res() :: pos_integer()
  def op_file_open_res, do: @op_file_open_res

  @doc "AFC `OP_FILE_READ` (`0x0F`) opcode."
  @spec op_file_read() :: pos_integer()
  def op_file_read, do: @op_file_read

  @doc "AFC `OP_FILE_CLOSE` (`0x14`) opcode."
  @spec op_file_close() :: pos_integer()
  def op_file_close, do: @op_file_close

  @doc "AFC read-only file open mode (`1`, `AFC_FOPEN_RDONLY`)."
  @spec mode_rdonly() :: pos_integer()
  def mode_rdonly, do: @mode_rdonly

  @doc """
  Maps an AFC `OP_STATUS` status code (`afc_error_t`) to `:ok`, an error reason
  atom, or `{:code, n}` for unrecognized codes.
  """
  @spec status_reason(integer()) :: :ok | atom() | {:code, integer()}
  def status_reason(0), do: :ok
  def status_reason(1), do: :unknown_error
  def status_reason(2), do: :op_header_invalid
  def status_reason(3), do: :no_resources
  def status_reason(4), do: :read_error
  def status_reason(5), do: :write_error
  def status_reason(6), do: :unknown_packet_type
  def status_reason(7), do: :invalid_arg
  def status_reason(8), do: :object_not_found
  def status_reason(9), do: :object_is_dir
  def status_reason(10), do: :perm_denied
  def status_reason(11), do: :service_not_connected
  def status_reason(12), do: :op_timeout
  def status_reason(13), do: :too_much_data
  def status_reason(14), do: :end_of_data
  def status_reason(15), do: :op_not_supported
  def status_reason(16), do: :object_exists
  def status_reason(17), do: :object_busy
  def status_reason(18), do: :no_space_left
  def status_reason(19), do: :op_would_block
  def status_reason(20), do: :io_error
  def status_reason(21), do: :op_interrupted
  def status_reason(22), do: :op_in_progress
  def status_reason(23), do: :internal_error
  def status_reason(30), do: :mux_error
  def status_reason(31), do: :no_mem
  def status_reason(32), do: :not_enough_data
  def status_reason(33), do: :dir_not_empty
  def status_reason(code) when is_integer(code), do: {:code, code}

  @doc """
  Encodes a raw AFC frame with a 40-byte little-endian header.
  """
  @spec encode_raw(
          non_neg_integer(),
          non_neg_integer(),
          binary(),
          binary(),
          non_neg_integer()
        ) :: {:ok, binary()} | {:error, Error.t()}
  def encode_raw(
        operation,
        packet_num,
        header_payload,
        data_payload,
        max_frame_size \\ @default_max_frame_size
      )

  def encode_raw(operation, packet_num, header_payload, data_payload, max_frame_size)
      when is_integer(operation) and operation >= 0 and operation <= @max_u64 and
             is_integer(packet_num) and packet_num >= 0 and packet_num <= @max_u64 and
             is_binary(header_payload) and is_binary(data_payload) and
             is_integer(max_frame_size) and max_frame_size >= @header_size do
    this_length = @header_size + byte_size(header_payload)
    entire_length = this_length + byte_size(data_payload)

    if entire_length > max_frame_size or entire_length > @max_u64 do
      {:error, Error.new(:invalid_frame, :frame_too_large)}
    else
      {:ok,
       <<@magic, entire_length::unsigned-little-64, this_length::unsigned-little-64,
         packet_num::unsigned-little-64, operation::unsigned-little-64, header_payload::binary,
         data_payload::binary>>}
    end
  end

  def encode_raw(_operation, _packet_num, _header_payload, _data_payload, max_frame_size)
      when not is_integer(max_frame_size) or max_frame_size < @header_size do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  def encode_raw(_operation, _packet_num, _header_payload, _data_payload, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_header)}
  end

  @doc """
  Validates and decodes a 40-byte AFC packet header before any body bytes are
  read or allocated.
  """
  @spec decode_header(binary(), non_neg_integer()) :: {:ok, header()} | {:error, Error.t()}
  def decode_header(header, max_frame_size \\ @default_max_frame_size)

  def decode_header(header, max_frame_size)
      when is_binary(header) and is_integer(max_frame_size) and max_frame_size >= @header_size do
    size = byte_size(header)

    cond do
      size < @header_size ->
        {:error, Error.new(:invalid_frame, :incomplete_frame)}

      size > @header_size ->
        {:error, Error.new(:invalid_frame, :trailing_bytes)}

      true ->
        <<magic::binary-size(8), entire_length::unsigned-little-64,
          this_length::unsigned-little-64, packet_num::unsigned-little-64,
          operation::unsigned-little-64>> = header

        validate_header(magic, entire_length, this_length, packet_num, operation, max_frame_size)
    end
  end

  def decode_header(_header, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  defp validate_header(magic, entire_length, this_length, packet_num, operation, max_frame_size) do
    cond do
      magic != @magic ->
        {:error, Error.new(:invalid_frame, :invalid_magic)}

      this_length < @header_size ->
        {:error, Error.new(:invalid_frame, :this_length_too_small)}

      entire_length < this_length ->
        {:error, Error.new(:invalid_frame, :entire_length_too_small)}

      entire_length > max_frame_size ->
        {:error, Error.new(:invalid_frame, :frame_too_large)}

      operation == @op_data and this_length != @header_size ->
        {:error, Error.new(:invalid_frame, :unexpected_header_payload)}

      true ->
        {:ok,
         %{
           entire_length: entire_length,
           this_length: this_length,
           packet_num: packet_num,
           operation: operation
         }}
    end
  end

  @doc """
  Splits a received body (`entire_length - 40` bytes) according to a validated
  header returned by `decode_header/2`, producing `%Cordial.Wire.AFCFrame{}`.
  """
  @spec decode_body(header(), binary()) :: {:ok, t()} | {:error, Error.t()}
  def decode_body(
        %{
          entire_length: entire_length,
          this_length: this_length,
          packet_num: packet_num,
          operation: operation
        },
        body
      )
      when is_integer(entire_length) and is_integer(this_length) and
             is_integer(packet_num) and is_integer(operation) and
             this_length >= @header_size and entire_length >= this_length and
             is_binary(body) do
    body_size = entire_length - @header_size
    actual_size = byte_size(body)

    cond do
      operation == @op_data and this_length != @header_size ->
        {:error, Error.new(:invalid_frame, :unexpected_header_payload)}

      actual_size < body_size ->
        {:error, Error.new(:invalid_frame, :incomplete_frame)}

      actual_size > body_size ->
        {:error, Error.new(:invalid_frame, :trailing_bytes)}

      true ->
        header_payload_size = this_length - @header_size
        data_payload_size = entire_length - this_length

        <<header_payload::binary-size(header_payload_size),
          data_payload::binary-size(data_payload_size)>> = body

        {:ok,
         %__MODULE__{
           operation: operation,
           packet_num: packet_num,
           header_payload: header_payload,
           data_payload: data_payload
         }}
    end
  end

  def decode_body(_header, _body) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Attempts to extract one raw AFC frame from the front of `buffer`.
  """
  @spec take_raw(binary(), non_neg_integer()) ::
          {:ok, t(), binary()} | {:more, binary()} | {:error, Error.t()}
  def take_raw(buffer, max_frame_size \\ @default_max_frame_size)

  def take_raw(buffer, max_frame_size)
      when is_binary(buffer) and is_integer(max_frame_size) and max_frame_size >= @header_size do
    if byte_size(buffer) < @header_size do
      {:more, buffer}
    else
      <<header_bin::binary-size(@header_size), rest::binary>> = buffer

      case decode_header(header_bin, max_frame_size) do
        {:ok, %{entire_length: entire_length} = header} ->
          body_size = entire_length - @header_size

          if byte_size(rest) < body_size do
            {:more, buffer}
          else
            <<body::binary-size(body_size), remaining::binary>> = rest

            case decode_body(header, body) do
              {:ok, frame} -> {:ok, frame, remaining}
              {:error, _} = error -> error
            end
          end

        {:error, _} = error ->
          error
      end
    end
  end

  def take_raw(_buffer, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Decodes an exact raw AFC frame (no trailing bytes permitted).
  """
  @spec decode_raw(binary(), non_neg_integer()) :: {:ok, t()} | {:error, Error.t()}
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
  Decodes a sequence of NUL-terminated strings (as returned by `OP_READ_DIR`
  and `OP_GET_FILE_INFO`). Rejects non-empty unterminated trailing bytes with
  `{:error, %Cordial.Error{reason: :invalid_frame, detail: :unterminated_string}}`.
  """
  @spec decode_null_strings(binary()) :: {:ok, [binary()]} | {:error, Error.t()}
  def decode_null_strings(binary) when is_binary(binary) do
    do_decode_null_strings(binary, [])
  end

  def decode_null_strings(_other) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Decodes alternating NUL-terminated key/value strings (as returned by
  `OP_GET_FILE_INFO`) into a map. Rejects odd token counts with
  `{:error, %Cordial.Error{reason: :invalid_frame, detail: :invalid_file_info}}`.
  """
  @spec decode_kv_pairs(binary()) :: {:ok, %{binary() => binary()}} | {:error, Error.t()}
  def decode_kv_pairs(binary) when is_binary(binary) do
    case decode_null_strings(binary) do
      {:ok, tokens} -> pair_tokens(tokens, %{})
      {:error, _} = error -> error
    end
  end

  def decode_kv_pairs(_other) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  defp do_decode_null_strings(<<>>, acc), do: {:ok, :lists.reverse(acc)}

  defp do_decode_null_strings(bin, acc) do
    case find_null(bin, 0) do
      {:found, idx} ->
        <<str::binary-size(idx), 0, rest::binary>> = bin
        do_decode_null_strings(rest, [str | acc])

      :not_found ->
        {:error, Error.new(:invalid_frame, :unterminated_string)}
    end
  end

  defp find_null(<<0, _rest::binary>>, idx), do: {:found, idx}
  defp find_null(<<_byte, rest::binary>>, idx), do: find_null(rest, idx + 1)
  defp find_null(<<>>, _idx), do: :not_found

  defp pair_tokens([], acc), do: {:ok, acc}

  defp pair_tokens([key, val | rest], acc) do
    pair_tokens(rest, Map.put(acc, key, val))
  end

  defp pair_tokens([_orphan], _acc) do
    {:error, Error.new(:invalid_frame, :invalid_file_info)}
  end
end
