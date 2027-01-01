defmodule Cordial.Wire.HTTP2 do
  @moduledoc """
  Pure minimal HTTP/2 frame codec for Apple's RemoteXPC dialect (RFC 9113).

  RemoteXPC runs over a simplified, non-HPACK HTTP/2 stream where `HEADERS`
  frames open channels with empty header blocks and XPC messages travel inside
  `DATA` frames.

  This module encodes the 24-byte HTTP/2 client connection preface and required
  frames (`DATA`, `HEADERS`, `SETTINGS`, `WINDOW_UPDATE`, `PING`, `RST_STREAM`,
  `GOAWAY`), and incrementally decodes fragmented or coalesced byte streams
  while validating frame lengths, stream identifiers, padding, and control-frame
  constraints.

  ## Verified subset (Lynx)

  Lean 4 laws in `laws/http2_xpc_laws_test.exs` symbolically verify:

    * Round-trip encoding and decoding of `DATA`, `HEADERS` (with `END_HEADERS`
      set, bounded header block, and `end_stream?` flag), `SETTINGS` `ACK` (for
      any `max_frame_size >= 0`), `WINDOW_UPDATE`, `PING` `ACK`, and
      `RST_STREAM` frames, plus payload extraction for `DATA`, `HEADERS`,
      `WINDOW_UPDATE`, `PING` `ACK`, and `RST_STREAM`.
    * Rejection of oversized frames (`:frame_too_large`), incomplete headers
      (`{:more, buffer}`), non-empty `SETTINGS` `ACK` payloads
      (`:invalid_settings_ack`), and stream-identifier violations (`DATA` on
      stream `0`, `SETTINGS` on non-zero streams).
    * Totality and TCP fragmentation invariance of `feed/3` across arbitrary
      byte splits (`feed(buf, a <> b, max)` equals feeding `a` then `b`).
  """

  import Bitwise, only: [band: 2]

  alias Cordial.Error

  @preface "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"
  @header_size 9
  @max_u24 0xFF_FFFF
  @max_u31 0x7FFF_FFFF
  @max_u32 0xFFFF_FFFF
  @min_max_frame_size 16_384
  @default_max_frame_size @max_u24

  @flag_ack 0x01
  @flag_end_stream 0x01
  @flag_end_headers 0x04
  @flag_padded 0x08
  @flag_priority 0x20

  @type frame_type ::
          :data
          | :headers
          | :priority
          | :rst_stream
          | :settings
          | :push_promise
          | :ping
          | :goaway
          | :window_update
          | :continuation
          | {:unknown, byte()}

  @type frame :: %{
          type: frame_type(),
          flags: byte(),
          stream_id: non_neg_integer(),
          payload: binary()
        }

  @type setting_name ::
          :header_table_size
          | :enable_push
          | :max_concurrent_streams
          | :initial_window_size
          | :max_frame_size
          | :max_header_list_size
          | non_neg_integer()

  @doc "Returns the 24-byte HTTP/2 client connection preface."
  @spec preface() :: binary()
  def preface, do: @preface

  @doc "Returns the 9-byte HTTP/2 frame header size."
  @spec header_size() :: pos_integer()
  def header_size, do: @header_size

  @doc "Returns the default maximum HTTP/2 frame payload size (`16_777_215`)."
  @spec default_max_frame_size() :: pos_integer()
  def default_max_frame_size, do: @default_max_frame_size

  @doc "Returns `true` if `frame` has the `ACK` flag (`0x01`) set."
  @spec ack?(frame()) :: boolean()
  def ack?(%{flags: flags}) when is_integer(flags), do: flag_set?(flags, @flag_ack)

  @doc "Returns `true` if `frame` has the `END_STREAM` flag (`0x01`) set."
  @spec end_stream?(frame()) :: boolean()
  def end_stream?(%{flags: flags}) when is_integer(flags), do: flag_set?(flags, @flag_end_stream)

  @doc "Returns `true` if `frame` has the `END_HEADERS` flag (`0x04`) set."
  @spec end_headers?(frame()) :: boolean()
  def end_headers?(%{flags: flags}) when is_integer(flags),
    do: flag_set?(flags, @flag_end_headers)

  @doc "Returns `true` if `frame` has the `PADDED` flag (`0x08`) set."
  @spec padded?(frame()) :: boolean()
  def padded?(%{flags: flags}) when is_integer(flags), do: flag_set?(flags, @flag_padded)

  @doc "Returns `true` if `frame` has the `PRIORITY` flag (`0x20`) set."
  @spec priority?(frame()) :: boolean()
  def priority?(%{flags: flags}) when is_integer(flags), do: flag_set?(flags, @flag_priority)

  # ---------------------------------------------------------------------------
  # Constructors
  # ---------------------------------------------------------------------------

  @doc "Builds a `DATA` frame for `stream_id`."
  @spec data_frame(pos_integer(), binary(), boolean()) :: frame()
  def data_frame(stream_id, payload, end_stream? \\ false)
      when is_integer(stream_id) and stream_id > 0 and stream_id <= @max_u31 and
             is_binary(payload) and is_boolean(end_stream?) do
    flags = if end_stream?, do: @flag_end_stream, else: 0
    %{type: :data, flags: flags, stream_id: stream_id, payload: payload}
  end

  @doc """
  Builds a `HEADERS` frame with `END_HEADERS` set to open `stream_id`.

  Defaults to an empty header block with `end_stream?: false`, matching
  RemoteXPC's non-HPACK channel opening frames.
  """
  @spec headers_frame(pos_integer(), binary(), boolean()) :: frame()
  def headers_frame(stream_id, header_block \\ <<>>, end_stream? \\ false)
      when is_integer(stream_id) and stream_id > 0 and stream_id <= @max_u31 and
             is_binary(header_block) and is_boolean(end_stream?) do
    flags = if end_stream?, do: @flag_end_headers + @flag_end_stream, else: @flag_end_headers
    %{type: :headers, flags: flags, stream_id: stream_id, payload: header_block}
  end

  @doc "Builds a `SETTINGS` frame from a list of `{setting_name, uint32}` pairs."
  @spec settings_frame([{setting_name(), non_neg_integer()}]) :: frame()
  def settings_frame(params) when is_list(params) do
    payload = encode_settings(params, <<>>)
    %{type: :settings, flags: 0, stream_id: 0, payload: payload}
  end

  @doc "Builds an empty `SETTINGS` `ACK` frame."
  @spec settings_ack_frame() :: frame()
  def settings_ack_frame do
    %{type: :settings, flags: @flag_ack, stream_id: 0, payload: <<>>}
  end

  @doc "Builds a `WINDOW_UPDATE` frame for `stream_id` (`0` for connection level)."
  @spec window_update_frame(non_neg_integer(), pos_integer()) :: frame()
  def window_update_frame(stream_id, increment)
      when is_integer(stream_id) and stream_id >= 0 and stream_id <= @max_u31 and
             is_integer(increment) and increment > 0 and increment <= @max_u31 do
    %{type: :window_update, flags: 0, stream_id: stream_id, payload: <<0::1, increment::31>>}
  end

  @doc "Builds a `PING` frame with an 8-byte `opaque` payload."
  @spec ping_frame(binary()) :: frame()
  def ping_frame(opaque) when is_binary(opaque) and byte_size(opaque) == 8 do
    %{type: :ping, flags: 0, stream_id: 0, payload: opaque}
  end

  @doc "Builds a `PING` `ACK` frame echoing the 8-byte `opaque` payload."
  @spec ping_ack_frame(binary()) :: frame()
  def ping_ack_frame(opaque) when is_binary(opaque) and byte_size(opaque) == 8 do
    %{type: :ping, flags: @flag_ack, stream_id: 0, payload: opaque}
  end

  @doc "Builds a `RST_STREAM` frame for `stream_id` with `error_code` (default `0x8` CANCEL)."
  @spec rst_stream_frame(pos_integer(), non_neg_integer()) :: frame()
  def rst_stream_frame(stream_id, error_code \\ 0x8)
      when is_integer(stream_id) and stream_id > 0 and stream_id <= @max_u31 and
             is_integer(error_code) and error_code >= 0 and error_code <= @max_u32 do
    %{type: :rst_stream, flags: 0, stream_id: stream_id, payload: <<error_code::unsigned-big-32>>}
  end

  @doc "Builds a `GOAWAY` frame with `last_stream_id`, `error_code`, and optional `debug_data`."
  @spec goaway_frame(non_neg_integer(), non_neg_integer(), binary()) :: frame()
  def goaway_frame(last_stream_id, error_code, debug_data \\ <<>>)
      when is_integer(last_stream_id) and last_stream_id >= 0 and last_stream_id <= @max_u31 and
             is_integer(error_code) and error_code >= 0 and error_code <= @max_u32 and
             is_binary(debug_data) do
    payload =
      <<0::1, last_stream_id::unsigned-big-31, error_code::unsigned-big-32, debug_data::binary>>

    %{type: :goaway, flags: 0, stream_id: 0, payload: payload}
  end

  # ---------------------------------------------------------------------------
  # Wire encoding & decoding
  # ---------------------------------------------------------------------------

  @doc """
  Encodes `frame` to a binary HTTP/2 wire frame, validating payload length,
  stream ID, padding, and control-frame constraints.
  """
  @spec encode_frame(frame(), non_neg_integer()) :: {:ok, binary()} | {:error, Error.t()}
  def encode_frame(frame, max_frame_size \\ @default_max_frame_size)

  def encode_frame(
        %{type: type, flags: flags, stream_id: stream_id, payload: payload},
        max_frame_size
      )
      when is_integer(flags) and flags >= 0 and flags <= 255 and
             is_integer(stream_id) and stream_id >= 0 and stream_id <= @max_u31 and
             is_binary(payload) and is_integer(max_frame_size) and max_frame_size >= 0 do
    size = byte_size(payload)

    with {:ok, type_code} <- encode_type(type),
         :ok <- check_encode_size(size, max_frame_size),
         :ok <- validate_header(type, flags, stream_id, size, max_frame_size),
         :ok <- validate_payload(type, flags, payload) do
      {:ok,
       <<size::unsigned-big-24, type_code::unsigned-8, flags::unsigned-8, 0::1,
         stream_id::unsigned-big-31, payload::binary>>}
    end
  end

  def encode_frame(_other, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Encodes `frame` to a binary HTTP/2 wire frame, raising `%Cordial.Error{}` on
  invalid input.
  """
  @spec encode_frame!(frame(), non_neg_integer()) :: binary()
  def encode_frame!(frame, max_frame_size \\ @default_max_frame_size) do
    case encode_frame(frame, max_frame_size) do
      {:ok, bin} -> bin
      {:error, err} -> raise err
    end
  end

  @doc """
  Attempts to extract and validate one HTTP/2 frame from the front of `buffer`.
  """
  @spec take_raw(binary(), non_neg_integer()) ::
          {:ok, frame(), binary()} | {:more, binary()} | {:error, Error.t()}
  def take_raw(buffer, max_frame_size \\ @default_max_frame_size)

  def take_raw(buffer, max_frame_size)
      when is_binary(buffer) and is_integer(max_frame_size) and max_frame_size >= 0 do
    if byte_size(buffer) < @header_size do
      {:more, buffer}
    else
      <<len::unsigned-big-24, type_code::unsigned-8, flags::unsigned-8, _r::1,
        stream_id::unsigned-big-31, rest::binary>> = buffer

      type = decode_type(type_code)

      case validate_header(type, flags, stream_id, len, max_frame_size) do
        :ok ->
          take_payload(buffer, rest, type, flags, stream_id, len)

        {:error, _} = error ->
          error
      end
    end
  end

  def take_raw(_buffer, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Decodes an exact HTTP/2 frame (no trailing bytes permitted).
  """
  @spec decode_frame(binary(), non_neg_integer()) :: {:ok, frame()} | {:error, Error.t()}
  def decode_frame(binary, max_frame_size \\ @default_max_frame_size)

  def decode_frame(binary, max_frame_size)
      when is_binary(binary) and is_integer(max_frame_size) and max_frame_size >= 0 do
    case take_raw(binary, max_frame_size) do
      {:ok, frame, <<>>} -> {:ok, frame}
      {:ok, _frame, _trailing} -> {:error, Error.new(:invalid_frame, :trailing_bytes)}
      {:more, _buf} -> {:error, Error.new(:invalid_frame, :incomplete_frame)}
      {:error, _} = error -> error
    end
  end

  def decode_frame(_binary, _max_frame_size) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Appends `chunk` to `buffer` and extracts all complete HTTP/2 frames in
  arrival order.

  Returns `{:ok, frames, rest}` when no framing error occurs, or
  `{:error, prefix_frames, error}` when a later frame violates bounds or
  protocol framing constraints, preserving any complete frames extracted before
  the error in arrival order.
  """
  @spec feed(binary(), binary(), non_neg_integer()) ::
          {:ok, [frame()], binary()} | {:error, [frame()], Error.t()}
  def feed(buffer, chunk, max_frame_size \\ @default_max_frame_size)

  def feed(buffer, chunk, max_frame_size)
      when is_binary(buffer) and is_binary(chunk) and is_integer(max_frame_size) and
             max_frame_size >= 0 do
    combined = <<buffer::binary, chunk::binary>>

    case drain(combined, max_frame_size, []) do
      {:ok, rev_frames, rest} -> {:ok, :lists.reverse(rev_frames), rest}
      {:error, rev_frames, err} -> {:error, :lists.reverse(rev_frames), err}
    end
  end

  def feed(_buffer, _chunk, _max_frame_size) do
    {:error, [], Error.new(:invalid_frame, :invalid_input)}
  end

  defp drain(data, max_frame_size, acc) do
    case take_raw(data, max_frame_size) do
      {:ok, frame, rest} -> drain(rest, max_frame_size, [frame | acc])
      {:more, rest} -> {:ok, acc, rest}
      {:error, err} -> {:error, acc, err}
    end
  end

  defp take_payload(buffer, rest, _type, _flags, _stream_id, len)
       when byte_size(rest) < len do
    {:more, buffer}
  end

  defp take_payload(_buffer, rest, type, flags, stream_id, len) do
    <<payload::binary-size(len), remaining::binary>> = rest

    case validate_payload(type, flags, payload) do
      :ok ->
        frame = %{type: type, flags: flags, stream_id: stream_id, payload: payload}
        {:ok, frame, remaining}

      {:error, _} = error ->
        error
    end
  end

  # ---------------------------------------------------------------------------
  # Payload decoders
  # ---------------------------------------------------------------------------

  @doc """
  Extracts unpadded data bytes from a `DATA` frame, stripping RFC 9113 §6.1
  padding when the `PADDED` flag is set.
  """
  @spec decode_data_payload(frame()) :: {:ok, binary()} | {:error, Error.t()}
  def decode_data_payload(%{type: :data, flags: flags, stream_id: sid, payload: payload})
      when is_integer(flags) and flags >= 0 and flags <= 255 and
             is_integer(sid) and sid > 0 and sid <= @max_u31 and is_binary(payload) do
    if flag_set?(flags, @flag_padded) do
      strip_padding(payload)
    else
      {:ok, payload}
    end
  end

  def decode_data_payload(%{type: :data, stream_id: 0}) do
    {:error, Error.new(:invalid_frame, {:invalid_stream_id, :data, 0})}
  end

  def decode_data_payload(_other), do: {:error, Error.new(:invalid_frame, :invalid_input)}

  @doc """
  Extracts the header block fragment from a `HEADERS` frame, stripping optional
  RFC 9113 §6.2 padding and priority fields.
  """
  @spec decode_headers_payload(frame()) :: {:ok, binary()} | {:error, Error.t()}
  def decode_headers_payload(%{type: :headers, flags: flags, stream_id: sid, payload: payload})
      when is_integer(flags) and flags >= 0 and flags <= 255 and
             is_integer(sid) and sid > 0 and sid <= @max_u31 and is_binary(payload) do
    padded? = flag_set?(flags, @flag_padded)
    priority? = flag_set?(flags, @flag_priority)

    with {:ok, unpadded} <- if(padded?, do: strip_padding(payload), else: {:ok, payload}) do
      strip_priority(unpadded, priority?)
    end
  end

  def decode_headers_payload(%{type: :headers, stream_id: 0}) do
    {:error, Error.new(:invalid_frame, {:invalid_stream_id, :headers, 0})}
  end

  def decode_headers_payload(_other), do: {:error, Error.new(:invalid_frame, :invalid_input)}

  @doc """
  Decodes the `{setting_name, value}` pairs from a `SETTINGS` frame payload,
  validating RFC 9113 §6.5 constraints.
  """
  @spec decode_settings(frame()) ::
          {:ok, [{setting_name(), non_neg_integer()}]} | {:error, Error.t()}
  def decode_settings(%{type: :settings, flags: flags, stream_id: 0, payload: payload})
      when is_integer(flags) and flags >= 0 and flags <= 255 and is_binary(payload) do
    cond do
      flag_set?(flags, @flag_ack) and payload != <<>> ->
        {:error, Error.new(:invalid_frame, :invalid_settings_ack)}

      rem(byte_size(payload), 6) != 0 ->
        {:error, Error.new(:invalid_frame, :invalid_settings_length)}

      true ->
        decode_settings_entries(payload, [])
    end
  end

  def decode_settings(%{type: :settings, stream_id: sid}) when is_integer(sid) and sid != 0 do
    {:error, Error.new(:invalid_frame, {:invalid_stream_id, :settings, sid})}
  end

  def decode_settings(_other), do: {:error, Error.new(:invalid_frame, :invalid_input)}

  @doc """
  Decodes the 31-bit window increment from a `WINDOW_UPDATE` frame.
  """
  @spec decode_window_update(frame()) :: {:ok, pos_integer()} | {:error, Error.t()}
  def decode_window_update(%{
        type: :window_update,
        stream_id: sid,
        payload: <<_r::1, increment::unsigned-big-31>>
      })
      when is_integer(sid) and sid >= 0 and sid <= @max_u31 and increment > 0 do
    {:ok, increment}
  end

  def decode_window_update(%{type: :window_update}) do
    {:error, Error.new(:invalid_frame, :invalid_window_update)}
  end

  def decode_window_update(_other), do: {:error, Error.new(:invalid_frame, :invalid_input)}

  @doc """
  Decodes the 8-byte opaque payload from a `PING` frame.
  """
  @spec decode_ping(frame()) :: {:ok, binary()} | {:error, Error.t()}
  def decode_ping(%{type: :ping, stream_id: 0, payload: <<_::binary-size(8)>> = opaque}) do
    {:ok, opaque}
  end

  def decode_ping(%{type: :ping, stream_id: sid}) when is_integer(sid) and sid != 0 do
    {:error, Error.new(:invalid_frame, {:invalid_stream_id, :ping, sid})}
  end

  def decode_ping(%{type: :ping}) do
    {:error, Error.new(:invalid_frame, :invalid_ping_length)}
  end

  def decode_ping(_other), do: {:error, Error.new(:invalid_frame, :invalid_input)}

  @doc """
  Decodes the 32-bit error code from a `RST_STREAM` frame.
  """
  @spec decode_rst_stream(frame()) :: {:ok, non_neg_integer()} | {:error, Error.t()}
  def decode_rst_stream(%{
        type: :rst_stream,
        stream_id: sid,
        payload: <<error_code::unsigned-big-32>>
      })
      when is_integer(sid) and sid > 0 and sid <= @max_u31 do
    {:ok, error_code}
  end

  def decode_rst_stream(%{type: :rst_stream, stream_id: 0}) do
    {:error, Error.new(:invalid_frame, {:invalid_stream_id, :rst_stream, 0})}
  end

  def decode_rst_stream(%{type: :rst_stream}) do
    {:error, Error.new(:invalid_frame, :invalid_rst_stream)}
  end

  def decode_rst_stream(_other), do: {:error, Error.new(:invalid_frame, :invalid_input)}

  @doc """
  Decodes `last_stream_id`, `error_code`, and `debug_data` from a `GOAWAY` frame.
  """
  @spec decode_goaway(frame()) ::
          {:ok,
           %{
             last_stream_id: non_neg_integer(),
             error_code: non_neg_integer(),
             debug_data: binary()
           }}
          | {:error, Error.t()}
  def decode_goaway(%{
        type: :goaway,
        stream_id: 0,
        payload:
          <<_r::1, last_stream_id::unsigned-big-31, error_code::unsigned-big-32, debug::binary>>
      }) do
    {:ok, %{last_stream_id: last_stream_id, error_code: error_code, debug_data: debug}}
  end

  def decode_goaway(%{type: :goaway, stream_id: sid}) when is_integer(sid) and sid != 0 do
    {:error, Error.new(:invalid_frame, {:invalid_stream_id, :goaway, sid})}
  end

  def decode_goaway(%{type: :goaway}) do
    {:error, Error.new(:invalid_frame, :invalid_goaway)}
  end

  def decode_goaway(_other), do: {:error, Error.new(:invalid_frame, :invalid_input)}

  # ---------------------------------------------------------------------------
  # Frame validation helpers
  # ---------------------------------------------------------------------------

  defp check_encode_size(size, max_frame_size) do
    if size > max_frame_size or size > @max_u24 do
      {:error, Error.new(:invalid_frame, :frame_too_large)}
    else
      :ok
    end
  end

  defp validate_header(type, flags, stream_id, len, max_frame_size) do
    if len > max_frame_size do
      {:error, Error.new(:invalid_frame, :frame_too_large)}
    else
      with :ok <- validate_stream_id(type, stream_id) do
        validate_header_length(type, flags, len)
      end
    end
  end

  defp validate_stream_id(type, 0) when type in [:settings, :ping, :goaway], do: :ok

  defp validate_stream_id(type, stream_id) when type in [:settings, :ping, :goaway] do
    {:error, Error.new(:invalid_frame, {:invalid_stream_id, type, stream_id})}
  end

  defp validate_stream_id(type, 0)
       when type in [:data, :headers, :priority, :rst_stream, :push_promise, :continuation] do
    {:error, Error.new(:invalid_frame, {:invalid_stream_id, type, 0})}
  end

  defp validate_stream_id(_type, _stream_id), do: :ok

  defp validate_header_length(:settings, flags, len) do
    cond do
      flag_set?(flags, @flag_ack) and len != 0 ->
        {:error, Error.new(:invalid_frame, :invalid_settings_ack)}

      not flag_set?(flags, @flag_ack) and rem(len, 6) != 0 ->
        {:error, Error.new(:invalid_frame, :invalid_settings_length)}

      true ->
        :ok
    end
  end

  defp validate_header_length(:ping, _flags, 8), do: :ok

  defp validate_header_length(:ping, _flags, _len),
    do: {:error, Error.new(:invalid_frame, :invalid_ping_length)}

  defp validate_header_length(:window_update, _flags, 4), do: :ok

  defp validate_header_length(:window_update, _flags, _len),
    do: {:error, Error.new(:invalid_frame, :invalid_window_update)}

  defp validate_header_length(:rst_stream, _flags, 4), do: :ok

  defp validate_header_length(:rst_stream, _flags, _len),
    do: {:error, Error.new(:invalid_frame, :invalid_rst_stream)}

  defp validate_header_length(:goaway, _flags, len) when len >= 8, do: :ok

  defp validate_header_length(:goaway, _flags, _len),
    do: {:error, Error.new(:invalid_frame, :invalid_goaway)}

  defp validate_header_length(:priority, _flags, 5), do: :ok

  defp validate_header_length(:priority, _flags, _len),
    do: {:error, Error.new(:invalid_frame, :invalid_priority_length)}

  defp validate_header_length(:data, flags, len) do
    if flag_set?(flags, @flag_padded) and len < 1 do
      {:error, Error.new(:invalid_frame, :invalid_http2_padding)}
    else
      :ok
    end
  end

  defp validate_header_length(:headers, flags, len) do
    padded? = flag_set?(flags, @flag_padded)
    priority? = flag_set?(flags, @flag_priority)
    min_len = if(padded?, do: 1, else: 0) + if(priority?, do: 5, else: 0)

    cond do
      len >= min_len -> :ok
      padded? -> {:error, Error.new(:invalid_frame, :invalid_http2_padding)}
      true -> {:error, Error.new(:invalid_frame, :invalid_headers_length)}
    end
  end

  defp validate_header_length(:push_promise, flags, len) do
    padded? = flag_set?(flags, @flag_padded)
    min_len = if padded?, do: 5, else: 4

    cond do
      len >= min_len -> :ok
      padded? -> {:error, Error.new(:invalid_frame, :invalid_http2_padding)}
      true -> {:error, Error.new(:invalid_frame, :invalid_push_promise_length)}
    end
  end

  defp validate_header_length(_type, _flags, _len), do: :ok

  defp validate_payload(:data, flags, payload) do
    if flag_set?(flags, @flag_padded) do
      case strip_padding(payload) do
        {:ok, _data} -> :ok
        {:error, _} = error -> error
      end
    else
      :ok
    end
  end

  defp validate_payload(:headers, flags, payload) do
    padded? = flag_set?(flags, @flag_padded)
    priority? = flag_set?(flags, @flag_priority)

    with {:ok, unpadded} <- if(padded?, do: strip_padding(payload), else: {:ok, payload}),
         {:ok, _block} <- strip_priority(unpadded, priority?) do
      :ok
    end
  end

  defp validate_payload(:push_promise, flags, payload) do
    if flag_set?(flags, @flag_padded) do
      case strip_padding(payload) do
        {:ok, unpadded} when byte_size(unpadded) >= 4 -> :ok
        {:ok, _short} -> {:error, Error.new(:invalid_frame, :invalid_http2_padding)}
        {:error, _} = error -> error
      end
    else
      :ok
    end
  end

  defp validate_payload(:window_update, _flags, <<_r::1, increment::unsigned-big-31>>)
       when increment > 0 do
    :ok
  end

  defp validate_payload(:window_update, _flags, _payload) do
    {:error, Error.new(:invalid_frame, :invalid_window_update)}
  end

  defp validate_payload(:settings, flags, payload) do
    if flag_set?(flags, @flag_ack) do
      :ok
    else
      validate_settings_payload(payload)
    end
  end

  defp validate_payload(_type, _flags, _payload), do: :ok

  defp strip_padding(<<pad_len::unsigned-8, rest::binary>>) when byte_size(rest) >= pad_len do
    data_len = byte_size(rest) - pad_len
    <<data::binary-size(data_len), _pad::binary-size(pad_len)>> = rest
    {:ok, data}
  end

  defp strip_padding(_invalid) do
    {:error, Error.new(:invalid_frame, :invalid_http2_padding)}
  end

  defp strip_priority(payload, false), do: {:ok, payload}

  defp strip_priority(<<_priority::binary-size(5), header_block::binary>>, true) do
    {:ok, header_block}
  end

  defp strip_priority(_short, true) do
    {:error, Error.new(:invalid_frame, :invalid_http2_padding)}
  end

  defp validate_settings_payload(<<>>), do: :ok

  defp validate_settings_payload(<<id::unsigned-big-16, value::unsigned-big-32, rest::binary>>) do
    case validate_setting_value(setting_name(id), value) do
      :ok -> validate_settings_payload(rest)
      {:error, _} = error -> error
    end
  end

  defp validate_setting_value(:enable_push, value) when value in [0, 1], do: :ok

  defp validate_setting_value(:enable_push, value) do
    {:error, Error.new(:invalid_frame, {:invalid_setting_value, :enable_push, value})}
  end

  defp validate_setting_value(:initial_window_size, value) when value <= @max_u31, do: :ok

  defp validate_setting_value(:initial_window_size, value) do
    {:error, Error.new(:invalid_frame, {:invalid_setting_value, :initial_window_size, value})}
  end

  defp validate_setting_value(:max_frame_size, value)
       when value >= @min_max_frame_size and value <= @max_u24 do
    :ok
  end

  defp validate_setting_value(:max_frame_size, value) do
    {:error, Error.new(:invalid_frame, {:invalid_setting_value, :max_frame_size, value})}
  end

  defp validate_setting_value(_name, _value), do: :ok

  # ---------------------------------------------------------------------------
  # Helpers
  # ---------------------------------------------------------------------------

  defp flag_set?(flags, mask), do: band(flags, mask) != 0

  defp encode_type(:data), do: {:ok, 0x0}
  defp encode_type(:headers), do: {:ok, 0x1}
  defp encode_type(:priority), do: {:ok, 0x2}
  defp encode_type(:rst_stream), do: {:ok, 0x3}
  defp encode_type(:settings), do: {:ok, 0x4}
  defp encode_type(:push_promise), do: {:ok, 0x5}
  defp encode_type(:ping), do: {:ok, 0x6}
  defp encode_type(:goaway), do: {:ok, 0x7}
  defp encode_type(:window_update), do: {:ok, 0x8}
  defp encode_type(:continuation), do: {:ok, 0x9}

  defp encode_type({:unknown, code}) when is_integer(code) and code >= 0 and code <= 255,
    do: {:ok, code}

  defp encode_type(_other), do: {:error, Error.new(:invalid_frame, :invalid_http2_type)}

  defp decode_type(0x0), do: :data
  defp decode_type(0x1), do: :headers
  defp decode_type(0x2), do: :priority
  defp decode_type(0x3), do: :rst_stream
  defp decode_type(0x4), do: :settings
  defp decode_type(0x5), do: :push_promise
  defp decode_type(0x6), do: :ping
  defp decode_type(0x7), do: :goaway
  defp decode_type(0x8), do: :window_update
  defp decode_type(0x9), do: :continuation
  defp decode_type(code), do: {:unknown, code}

  defp encode_settings([], acc), do: acc

  defp encode_settings([{name, value} | rest], acc)
       when is_integer(value) and value >= 0 and value <= @max_u32 do
    id = setting_id(name)
    encode_settings(rest, <<acc::binary, id::unsigned-big-16, value::unsigned-big-32>>)
  end

  defp setting_id(:header_table_size), do: 0x1
  defp setting_id(:enable_push), do: 0x2
  defp setting_id(:max_concurrent_streams), do: 0x3
  defp setting_id(:initial_window_size), do: 0x4
  defp setting_id(:max_frame_size), do: 0x5
  defp setting_id(:max_header_list_size), do: 0x6
  defp setting_id(id) when is_integer(id) and id >= 0 and id <= 0xFFFF, do: id

  defp decode_settings_entries(<<>>, acc), do: {:ok, :lists.reverse(acc)}

  defp decode_settings_entries(
         <<id::unsigned-big-16, value::unsigned-big-32, rest::binary>>,
         acc
       ) do
    name = setting_name(id)

    case validate_setting_value(name, value) do
      :ok -> decode_settings_entries(rest, [{name, value} | acc])
      {:error, _} = error -> error
    end
  end

  defp setting_name(0x1), do: :header_table_size
  defp setting_name(0x2), do: :enable_push
  defp setting_name(0x3), do: :max_concurrent_streams
  defp setting_name(0x4), do: :initial_window_size
  defp setting_name(0x5), do: :max_frame_size
  defp setting_name(0x6), do: :max_header_list_size
  defp setting_name(id), do: id
end
