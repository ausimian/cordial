defmodule Cordial.Machine.RemoteXPC do
  @moduledoc """
  Pure Sans-I/O protocol state machine for single-exchange RemoteXPC discovery
  over simplified HTTP/2.

  Drives one RemoteXPC discovery handshake on a short-lived connection:

    1. Emits the 24-byte HTTP/2 client connection preface, initial `SETTINGS`,
       and connection `WINDOW_UPDATE`, deferring any server-first bytes that
       arrived in `:idle` until after the client preface is emitted.
    2. Upon receiving the peer's `SETTINGS` frame, applies peer
       `SETTINGS_MAX_FRAME_SIZE`, acknowledges `SETTINGS`, opens Stream 1
       (root) and Stream 3 (reply) with RemoteXPC initialization messages, and
       optionally sends a client RSD handshake dictionary on Stream 1.
    3. Reassembles inbound `DATA` payloads on Stream 1 and Stream 3 in
       **independent XPC buffers** so interleaved control messages on Stream 3
       cannot corrupt fragmented messages on Stream 1 (or vice versa), skips
       header-only (`nil`) and empty-dictionary (`%{}`) control messages,
       acknowledges `PING` frames, and replenishes HTTP/2 receive windows.
    4. Completes with `{:reply, {:ok, peer_info}}` and `:close` on the first
       non-empty XPC dictionary reply, or transitions cleanly to `:closed` with
       `{:reply, {:error, %Cordial.Error{}}}` and `:close` on terminal events
       (`GOAWAY`, `RST_STREAM` on stream 1/3, `:timeout`, `:closed`, transport
       error, or malformed HTTP/2 or XPC frames).

  Like `Cordial.Machine.Lockdown` and `Cordial.Machine.AFC`, this machine has
  no caller queue and models a single synchronous operation driven in the
  calling process.
  """

  alias Cordial.Error
  alias Cordial.Wire.{HTTP2, XPC}

  @initial_window_size 1_048_576
  @max_concurrent_streams 100
  @window_increment 983_041
  @default_peer_max_frame 16_384
  @max_frame_size_limit 16_777_215
  @default_max_frame_size 16 * 1024 * 1024
  @window_replenish_threshold 262_144

  @root_stream 1
  @reply_stream 3

  @type phase :: :idle | :awaiting_settings | :awaiting_reply | :closed

  @type event ::
          {:start, map() | nil}
          | {:data, binary()}
          | :timeout
          | :closed
          | {:error, term()}

  @type action ::
          {:send, binary()}
          | {:reply, {:ok, map()} | {:error, Error.t()}}
          | :close

  @type t :: %__MODULE__{
          phase: phase(),
          max_frame_size: non_neg_integer(),
          client_dict: map() | nil,
          h2_buffer: binary(),
          pre_handshake_data: binary(),
          xpc_buffer_1: binary(),
          xpc_buffer_3: binary(),
          peer_max_frame: pos_integer(),
          owed_connection: non_neg_integer(),
          owed_stream_1: non_neg_integer(),
          owed_stream_3: non_neg_integer()
        }

  defstruct phase: :idle,
            max_frame_size: @default_max_frame_size,
            client_dict: nil,
            h2_buffer: <<>>,
            pre_handshake_data: <<>>,
            xpc_buffer_1: <<>>,
            xpc_buffer_3: <<>>,
            peer_max_frame: @default_peer_max_frame,
            owed_connection: 0,
            owed_stream_1: 0,
            owed_stream_3: 0

  @doc """
  Creates a fresh `Cordial.Machine.RemoteXPC` in the `:idle` phase.
  """
  @spec new(non_neg_integer()) :: t()
  def new(max_frame_size \\ @default_max_frame_size)
      when is_integer(max_frame_size) and max_frame_size >= 0 do
    %__MODULE__{max_frame_size: max_frame_size}
  end

  @doc """
  Advances the RemoteXPC discovery state machine by one `event`, returning
  `{next_state, actions}`.
  """
  @spec step(t(), event()) :: {t(), [action()]}
  def step(%__MODULE__{phase: :closed} = state, {:start, _client_dict}) do
    {state, [{:reply, {:error, Error.new(:closed)}}]}
  end

  def step(%__MODULE__{phase: :closed} = state, _event) do
    {state, []}
  end

  def step(%__MODULE__{phase: :idle, pre_handshake_data: buffered} = state, {:start, client_dict})
      when is_nil(client_dict) or is_map(client_dict) do
    preface_wire = build_client_preface()

    next = %{
      state
      | phase: :awaiting_settings,
        client_dict: client_dict,
        pre_handshake_data: <<>>
    }

    if buffered == <<>> do
      {next, [{:send, preface_wire}]}
    else
      {after_buf, buf_actions} = feed_h2_chunk(next, buffered)
      {after_buf, [{:send, preface_wire} | buf_actions]}
    end
  end

  def step(%__MODULE__{phase: :idle} = state, {:start, _invalid}) do
    {state, [{:reply, {:error, Error.new(:invalid_frame, :invalid_input)}}]}
  end

  def step(%__MODULE__{phase: phase} = state, {:start, _client_dict}) do
    {state, [{:reply, {:error, Error.new(:invalid_state, phase)}}]}
  end

  def step(%__MODULE__{phase: :idle, pre_handshake_data: prev} = state, {:data, chunk})
      when is_binary(chunk) do
    # Hold any server-first bytes (such as an immediate peer SETTINGS frame)
    # until the client emits its HTTP/2 connection preface.
    {%{state | pre_handshake_data: <<prev::binary, chunk::binary>>}, []}
  end

  def step(%__MODULE__{} = state, {:data, chunk}) when is_binary(chunk) do
    feed_h2_chunk(state, chunk)
  end

  def step(%__MODULE__{phase: :idle} = state, :timeout) do
    {state, []}
  end

  def step(%__MODULE__{} = state, :timeout) do
    fail_and_close(state, Error.new(:timeout))
  end

  def step(%__MODULE__{} = state, :closed) do
    fail_and_close(state, Error.new(:closed))
  end

  def step(%__MODULE__{} = state, {:error, %Error{} = err}) do
    fail_and_close(state, err)
  end

  def step(%__MODULE__{} = state, {:error, reason}) do
    fail_and_close(state, Error.new(:transport_error, reason))
  end

  def step(%__MODULE__{} = state, _other) do
    {state, []}
  end

  # ---------------------------------------------------------------------------
  # HTTP/2 frame processing
  # ---------------------------------------------------------------------------

  defp feed_h2_chunk(
         %__MODULE__{h2_buffer: h2_buffer, max_frame_size: max_frame_size} = state,
         chunk
       ) do
    case HTTP2.feed(h2_buffer, chunk, max_frame_size) do
      {:ok, frames, rest} ->
        process_frames(%{state | h2_buffer: rest}, frames, [])

      {:error, prefix_frames, err} ->
        case process_frames(state, prefix_frames, []) do
          {%__MODULE__{phase: :closed} = after_prefix, prefix_actions} ->
            {after_prefix, prefix_actions}

          {after_prefix, prefix_actions} ->
            {closed_state, close_actions} = fail_and_close(after_prefix, err)
            {closed_state, prefix_actions ++ close_actions}
        end
    end
  end

  defp process_frames(%__MODULE__{phase: :closed} = state, _frames, rev_actions) do
    {state, :lists.reverse(rev_actions)}
  end

  defp process_frames(state, [], rev_actions) do
    {state, :lists.reverse(rev_actions)}
  end

  defp process_frames(state, [frame | rest], rev_actions) do
    {next_state, actions} = handle_frame(state, frame)
    process_frames(next_state, rest, :lists.reverse(actions) ++ rev_actions)
  end

  defp handle_frame(state, %{type: :settings} = frame) do
    if HTTP2.ack?(frame) do
      {state, []}
    else
      handle_peer_settings(state, frame)
    end
  end

  defp handle_frame(state, %{type: :ping, payload: payload} = frame) do
    cond do
      HTTP2.ack?(frame) ->
        {state, []}

      byte_size(payload) == 8 ->
        case HTTP2.encode_frame(HTTP2.ping_ack_frame(payload)) do
          {:ok, ack_wire} -> {state, [{:send, ack_wire}]}
          {:error, err} -> fail_and_close(state, err)
        end

      true ->
        fail_and_close(state, Error.new(:invalid_frame, :invalid_ping_length))
    end
  end

  defp handle_frame(
         %__MODULE__{phase: :awaiting_settings} = state,
         %{type: type}
       )
       when type in [:data, :headers, :push_promise, :continuation] do
    fail_and_close(state, Error.new(:invalid_frame, :unexpected_frame_before_settings))
  end

  defp handle_frame(state, %{type: :data, stream_id: sid, payload: wire_payload} = frame)
       when sid in [@root_stream, @reply_stream] do
    wire_len = byte_size(wire_payload)

    case HTTP2.decode_data_payload(frame) do
      {:ok, payload} ->
        {state, credit_actions} = track_inbound_credit(state, sid, wire_len)
        state = append_stream_xpc(state, sid, payload)
        {next_state, msg_actions} = drain_stream_xpc(state, sid, [])
        finish_data_frame(next_state, sid, frame, credit_actions ++ msg_actions)

      {:error, err} ->
        fail_and_close(state, err)
    end
  end

  defp handle_frame(state, %{type: :data, payload: payload}) do
    # Non-RemoteXPC streams are ignored, but still count against connection window.
    track_connection_credit_only(state, byte_size(payload))
  end

  defp handle_frame(state, %{type: :goaway} = frame) do
    detail =
      case HTTP2.decode_goaway(frame) do
        {:ok, info} -> {:goaway, info}
        {:error, _} -> :goaway
      end

    fail_and_close(state, Error.new(:xpc_error, detail))
  end

  defp handle_frame(state, %{type: :rst_stream, stream_id: sid} = frame)
       when sid in [@root_stream, @reply_stream] do
    detail =
      case HTTP2.decode_rst_stream(frame) do
        {:ok, code} -> {:rst_stream, sid, code}
        {:error, _} -> {:rst_stream, sid}
      end

    fail_and_close(state, Error.new(:xpc_error, detail))
  end

  # HEADERS, WINDOW_UPDATE, PRIORITY, unknown frames, or non-control RST_STREAM.
  defp handle_frame(state, _frame) do
    {state, []}
  end

  defp finish_data_frame(%__MODULE__{phase: :closed} = state, _sid, _frame, actions) do
    {state, actions}
  end

  defp finish_data_frame(state, sid, frame, actions) do
    if HTTP2.end_stream?(frame) and stream_xpc_buffer(state, sid) != <<>> do
      {closed_state, close_actions} =
        fail_and_close(state, Error.new(:invalid_frame, :incomplete_xpc_body))

      {closed_state, actions ++ close_actions}
    else
      {state, actions}
    end
  end

  # ---------------------------------------------------------------------------
  # Peer SETTINGS -> RemoteXPC channel init
  # ---------------------------------------------------------------------------

  defp handle_peer_settings(state, frame) do
    case HTTP2.decode_settings(frame) do
      {:ok, params} ->
        case HTTP2.encode_frame(HTTP2.settings_ack_frame()) do
          {:ok, ack} ->
            state = apply_peer_settings(state, params)
            on_peer_settings(state, ack)

          {:error, err} ->
            fail_and_close(state, err)
        end

      {:error, err} ->
        fail_and_close(state, err)
    end
  end

  defp on_peer_settings(
         %__MODULE__{
           phase: :awaiting_settings,
           client_dict: client_dict,
           peer_max_frame: peer_max_frame
         } = state,
         ack_wire
       ) do
    case build_xpc_init_wire(client_dict, peer_max_frame) do
      {:ok, init_wire} ->
        next = %{state | phase: :awaiting_reply, client_dict: nil}
        {next, [{:send, <<ack_wire::binary, init_wire::binary>>}]}

      {:error, err} ->
        fail_and_close(state, err)
    end
  end

  defp on_peer_settings(state, ack_wire) do
    {state, [{:send, ack_wire}]}
  end

  defp apply_peer_settings(state, []), do: state

  defp apply_peer_settings(state, [{:max_frame_size, size} | rest]) do
    clamped = size |> max(@default_peer_max_frame) |> min(@max_frame_size_limit)
    apply_peer_settings(%{state | peer_max_frame: clamped}, rest)
  end

  defp apply_peer_settings(state, [_other | rest]) do
    apply_peer_settings(state, rest)
  end

  # ---------------------------------------------------------------------------
  # Independent per-stream XPC reassembly
  # ---------------------------------------------------------------------------

  defp append_stream_xpc(%__MODULE__{xpc_buffer_1: buf} = state, @root_stream, payload) do
    %{state | xpc_buffer_1: <<buf::binary, payload::binary>>}
  end

  defp append_stream_xpc(%__MODULE__{xpc_buffer_3: buf} = state, @reply_stream, payload) do
    %{state | xpc_buffer_3: <<buf::binary, payload::binary>>}
  end

  defp stream_xpc_buffer(%__MODULE__{xpc_buffer_1: buf}, @root_stream), do: buf
  defp stream_xpc_buffer(%__MODULE__{xpc_buffer_3: buf}, @reply_stream), do: buf

  defp put_stream_xpc_buffer(state, @root_stream, buf), do: %{state | xpc_buffer_1: buf}
  defp put_stream_xpc_buffer(state, @reply_stream, buf), do: %{state | xpc_buffer_3: buf}

  defp drain_stream_xpc(%__MODULE__{phase: :closed} = state, _sid, rev_actions) do
    {state, :lists.reverse(rev_actions)}
  end

  defp drain_stream_xpc(%__MODULE__{max_frame_size: max_frame_size} = state, sid, rev_actions) do
    buf = stream_xpc_buffer(state, sid)

    case XPC.take_message(buf, max_frame_size) do
      {:ok, msg, rest} ->
        state = put_stream_xpc_buffer(state, sid, rest)
        {next_state, actions} = handle_xpc_message(state, msg)
        drain_stream_xpc(next_state, sid, :lists.reverse(actions) ++ rev_actions)

      {:more, _buf} ->
        {state, :lists.reverse(rev_actions)}

      {:error, err} ->
        {closed_state, close_actions} = fail_and_close(state, err)
        {closed_state, :lists.reverse(rev_actions) ++ close_actions}
    end
  end

  # Complete discovery on the first non-empty XPC dictionary once channels are open.
  # Header-only (`nil`) and empty-dictionary (`%{}`) control messages are skipped.
  defp handle_xpc_message(%__MODULE__{phase: :awaiting_reply} = state, %{body: body})
       when is_map(body) and map_size(body) > 0 do
    {closed(state), [{:reply, {:ok, body}}, :close]}
  end

  defp handle_xpc_message(state, _control_or_early_msg) do
    {state, []}
  end

  # ---------------------------------------------------------------------------
  # Terminal failure helpers
  # ---------------------------------------------------------------------------

  defp fail_and_close(%__MODULE__{phase: :idle} = state, _err) do
    {closed(state), [:close]}
  end

  defp fail_and_close(%__MODULE__{} = state, err) do
    {closed(state), [{:reply, {:error, err}}, :close]}
  end

  defp closed(state) do
    %{
      state
      | phase: :closed,
        client_dict: nil,
        h2_buffer: <<>>,
        pre_handshake_data: <<>>,
        xpc_buffer_1: <<>>,
        xpc_buffer_3: <<>>,
        owed_connection: 0,
        owed_stream_1: 0,
        owed_stream_3: 0
    }
  end

  # ---------------------------------------------------------------------------
  # Flow control replenishment
  # ---------------------------------------------------------------------------

  defp track_inbound_credit(state, _sid, 0), do: {state, []}

  defp track_inbound_credit(
         %__MODULE__{owed_connection: oc, owed_stream_1: os1} = state,
         @root_stream,
         len
       ) do
    state = %{state | owed_connection: oc + len, owed_stream_1: os1 + len}
    maybe_replenish(state)
  end

  defp track_inbound_credit(
         %__MODULE__{owed_connection: oc, owed_stream_3: os3} = state,
         @reply_stream,
         len
       ) do
    state = %{state | owed_connection: oc + len, owed_stream_3: os3 + len}
    maybe_replenish(state)
  end

  defp track_connection_credit_only(state, 0), do: {state, []}

  defp track_connection_credit_only(%__MODULE__{owed_connection: oc} = state, len) do
    state = %{state | owed_connection: oc + len}
    maybe_replenish(state)
  end

  defp maybe_replenish(
         %__MODULE__{owed_connection: oc, owed_stream_1: os1, owed_stream_3: os3} = state
       ) do
    if oc >= @window_replenish_threshold or
         os1 >= @window_replenish_threshold or
         os3 >= @window_replenish_threshold do
      wire =
        <<>>
        |> maybe_append_window_update(0, oc)
        |> maybe_append_window_update(@root_stream, os1)
        |> maybe_append_window_update(@reply_stream, os3)

      next = %{state | owed_connection: 0, owed_stream_1: 0, owed_stream_3: 0}
      {next, [{:send, wire}]}
    else
      {state, []}
    end
  end

  defp maybe_append_window_update(acc, _sid, 0), do: acc

  defp maybe_append_window_update(acc, sid, inc) do
    case HTTP2.encode_frame(HTTP2.window_update_frame(sid, inc)) do
      {:ok, frame} -> <<acc::binary, frame::binary>>
      {:error, _err} -> acc
    end
  end

  # ---------------------------------------------------------------------------
  # Wire builders
  # ---------------------------------------------------------------------------

  defp build_client_preface do
    {:ok, settings} =
      HTTP2.settings_frame(
        initial_window_size: @initial_window_size,
        max_concurrent_streams: @max_concurrent_streams
      )
      |> HTTP2.encode_frame()

    {:ok, window_update} =
      HTTP2.window_update_frame(0, @window_increment)
      |> HTTP2.encode_frame()

    <<HTTP2.preface()::binary, settings::binary, window_update::binary>>
  end

  defp build_xpc_init_wire(client_dict, max_frame) do
    with {:ok, empty_dict_msg} <- XPC.encode_message(%{}, 0, []),
         {:ok, file_open_msg} <- XPC.encode_message(nil, 0, 0x0201),
         {:ok, init_reply_msg} <- XPC.encode_message(nil, 0, [:init_handshake]),
         {:ok, root_headers} <- HTTP2.encode_frame(HTTP2.headers_frame(@root_stream)),
         {:ok, reply_headers} <- HTTP2.encode_frame(HTTP2.headers_frame(@reply_stream)),
         {:ok, root_open} <- chunk_data_frames(@root_stream, empty_dict_msg, max_frame, <<>>),
         {:ok, root_flags} <- chunk_data_frames(@root_stream, file_open_msg, max_frame, <<>>),
         {:ok, reply_init} <- chunk_data_frames(@reply_stream, init_reply_msg, max_frame, <<>>),
         {:ok, client_frames} <- encode_optional_client_handshake(client_dict, max_frame) do
      {:ok,
       <<root_headers::binary, root_open::binary, root_flags::binary, reply_headers::binary,
         reply_init::binary, client_frames::binary>>}
    end
  end

  defp encode_optional_client_handshake(nil, _max_frame), do: {:ok, <<>>}

  defp encode_optional_client_handshake(dict, max_frame) when is_map(dict) do
    with {:ok, payload} <- XPC.encode_message(dict, 1, []) do
      chunk_data_frames(@root_stream, payload, max_frame, <<>>)
    end
  end

  defp chunk_data_frames(_stream_id, <<>>, _max_frame, acc), do: {:ok, acc}

  defp chunk_data_frames(stream_id, payload, max_frame, acc)
       when byte_size(payload) <= max_frame do
    with {:ok, frame} <- HTTP2.encode_frame(HTTP2.data_frame(stream_id, payload)) do
      {:ok, <<acc::binary, frame::binary>>}
    end
  end

  defp chunk_data_frames(stream_id, payload, max_frame, acc) do
    <<chunk::binary-size(max_frame), rest::binary>> = payload

    with {:ok, frame} <- HTTP2.encode_frame(HTTP2.data_frame(stream_id, chunk)) do
      chunk_data_frames(stream_id, rest, max_frame, <<acc::binary, frame::binary>>)
    end
  end
end
