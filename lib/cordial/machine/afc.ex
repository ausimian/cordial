defmodule Cordial.Machine.AFC do
  @moduledoc """
  Pure Sans-I/O single-exchange state machine for one read-only Apple File
  Conduit (`com.apple.afc`) channel.

  The machine accepts one request at a time with an explicit `packet_num`,
  emits the corresponding `%Cordial.Wire.AFCFrame{}`, and correlates the reply
  strictly against `packet_num`:

    * Matching `OP_STATUS` with `code != 0` returns a recoverable
      `{:error, %Cordial.Error{reason: :afc_error, detail: reason}}` and leaves
      the machine `:open`.
    * `packet_num` mismatch, unexpected opcode, non-empty `OP_DATA`
      `header_payload`, malformed status/open/NUL/KV payload, `:timeout` while
      in flight, `:closed`, or `{:error, reason}` fails the pending request,
      transitions to `:closed`, and emits `:close`.
    * `:timeout` when idle is ignored.
    * Requests in `:closed` phase are rejected with
      `{:error, %Cordial.Error{reason: :closed}}` without emitting `:send`.
  """

  alias Cordial.Error
  alias Cordial.Wire.AFCFrame

  @op_status AFCFrame.op_status()
  @op_data AFCFrame.op_data()
  @op_read_dir AFCFrame.op_read_dir()
  @op_get_file_info AFCFrame.op_get_file_info()
  @op_file_open AFCFrame.op_file_open()
  @op_file_open_res AFCFrame.op_file_open_res()
  @op_file_read AFCFrame.op_file_read()
  @op_file_close AFCFrame.op_file_close()
  @mode_rdonly AFCFrame.mode_rdonly()
  @max_u64 0xFFFF_FFFF_FFFF_FFFF

  @type phase :: :open | :closed

  @type request ::
          {:read_dir, path :: binary()}
          | {:file_info, path :: binary()}
          | {:file_open_ro, path :: binary()}
          | {:file_read, handle :: non_neg_integer(), size :: pos_integer()}
          | {:file_close, handle :: non_neg_integer()}

  @type action ::
          {:send, AFCFrame.t()}
          | {:reply, term()}
          | :close

  @type t :: %__MODULE__{
          phase: phase(),
          pending: nil | {non_neg_integer(), request()}
        }

  defstruct phase: :open,
            pending: nil

  @doc """
  Creates a new `AFC` state machine in the `:open` phase.
  """
  @spec new() :: t()
  def new, do: %__MODULE__{}

  @doc """
  Advances the `AFC` state machine by one event, returning `{next_state, actions}`.

  Events are `{:request, packet_num, request}`, `{:frame, %AFCFrame{}}`,
  `:timeout`, `:closed`, and `{:error, reason}`.
  """
  @spec step(t(), term()) :: {t(), [action()]}

  # Requests on a closed channel fail immediately without sending.
  def step(%__MODULE__{phase: :closed} = state, {:request, _packet_num, _request}) do
    {state, [{:reply, {:error, Error.new(:closed)}}]}
  end

  # One request at a time. A second request emits no wire frame.
  def step(%__MODULE__{pending: pending} = state, {:request, _packet_num, _request})
      when pending != nil do
    {state, [{:reply, {:error, Error.new(:invalid_state, :busy)}}]}
  end

  def step(%__MODULE__{phase: :open, pending: nil} = state, {:request, packet_num, request})
      when is_integer(packet_num) and packet_num >= 0 and packet_num <= @max_u64 do
    dispatch(state, packet_num, request)
  end

  def step(%__MODULE__{phase: :open, pending: nil} = state, {:request, _packet_num, _request}) do
    {state, [{:reply, {:error, Error.new(:invalid_frame, :invalid_packet_num)}}]}
  end

  # Ignore frames once closed.
  def step(%__MODULE__{phase: :closed} = state, {:frame, _frame}), do: {state, []}

  # Unsolicited frames while idle desync the channel.
  def step(%__MODULE__{pending: nil} = state, {:frame, _frame}) do
    fail_and_close(state, Error.new(:invalid_frame, :unexpected_unsolicited_data))
  end

  def step(%__MODULE__{pending: {expected_num, request}} = state, {:frame, %AFCFrame{} = frame}) do
    if frame.packet_num != expected_num do
      fail_and_close(
        state,
        Error.new(:invalid_frame, {:packet_num_mismatch, expected_num, frame.packet_num})
      )
    else
      handle_response(state, request, frame)
    end
  end

  def step(%__MODULE__{pending: pending} = state, {:frame, _frame}) when pending != nil do
    fail_and_close(state, Error.new(:invalid_frame, :expected_afc_frame))
  end

  # Timeout: ignored when closed or idle; closes when a request is in flight.
  def step(%__MODULE__{phase: :closed} = state, :timeout), do: {state, []}
  def step(%__MODULE__{pending: nil} = state, :timeout), do: {state, []}

  def step(%__MODULE__{pending: pending} = state, :timeout) when pending != nil do
    fail_and_close(state, Error.new(:timeout))
  end

  # Transport closed or errored: fail any pending request and close.
  def step(%__MODULE__{phase: :closed} = state, :closed), do: {state, []}

  def step(%__MODULE__{} = state, :closed) do
    fail_and_close(state, Error.new(:closed))
  end

  def step(%__MODULE__{phase: :closed} = state, {:error, _reason}), do: {state, []}

  def step(%__MODULE__{} = state, {:error, %Error{} = err}) do
    fail_and_close(state, err)
  end

  def step(%__MODULE__{} = state, {:error, reason}) do
    fail_and_close(state, Error.new(:transport_error, reason))
  end

  def step(%__MODULE__{} = state, _other), do: {state, []}

  # ---------------------------------------------------------------------------
  # Request dispatch (always called in :open phase with pending == nil)
  # ---------------------------------------------------------------------------

  defp dispatch(state, packet_num, {:read_dir, path} = request) when is_binary(path) do
    frame = %AFCFrame{
      operation: @op_read_dir,
      packet_num: packet_num,
      header_payload: <<path::binary, 0>>,
      data_payload: <<>>
    }

    {%{state | pending: {packet_num, request}}, [{:send, frame}]}
  end

  defp dispatch(state, packet_num, {:file_info, path} = request) when is_binary(path) do
    frame = %AFCFrame{
      operation: @op_get_file_info,
      packet_num: packet_num,
      header_payload: <<path::binary, 0>>,
      data_payload: <<>>
    }

    {%{state | pending: {packet_num, request}}, [{:send, frame}]}
  end

  defp dispatch(state, packet_num, {:file_open_ro, path} = request) when is_binary(path) do
    frame = %AFCFrame{
      operation: @op_file_open,
      packet_num: packet_num,
      header_payload: <<@mode_rdonly::unsigned-little-64, path::binary, 0>>,
      data_payload: <<>>
    }

    {%{state | pending: {packet_num, request}}, [{:send, frame}]}
  end

  defp dispatch(state, packet_num, {:file_read, handle, size} = request)
       when is_integer(handle) and handle >= 0 and handle <= @max_u64 and
              is_integer(size) and size > 0 and size <= @max_u64 do
    frame = %AFCFrame{
      operation: @op_file_read,
      packet_num: packet_num,
      header_payload: <<handle::unsigned-little-64, size::unsigned-little-64>>,
      data_payload: <<>>
    }

    {%{state | pending: {packet_num, request}}, [{:send, frame}]}
  end

  defp dispatch(state, packet_num, {:file_close, handle} = request)
       when is_integer(handle) and handle >= 0 and handle <= @max_u64 do
    frame = %AFCFrame{
      operation: @op_file_close,
      packet_num: packet_num,
      header_payload: <<handle::unsigned-little-64>>,
      data_payload: <<>>
    }

    {%{state | pending: {packet_num, request}}, [{:send, frame}]}
  end

  defp dispatch(state, _packet_num, _invalid) do
    {state, [{:reply, {:error, Error.new(:invalid_frame, :invalid_request)}}]}
  end

  # ---------------------------------------------------------------------------
  # Response handling (packet_num already verified)
  # ---------------------------------------------------------------------------

  defp handle_response(state, request, %AFCFrame{
         operation: @op_status,
         header_payload: <<code::unsigned-little-64>>,
         data_payload: <<>>
       }) do
    if code == 0 do
      handle_ok_status(state, request)
    else
      {%{state | pending: nil},
       [{:reply, {:error, Error.new(:afc_error, AFCFrame.status_reason(code))}}]}
    end
  end

  defp handle_response(state, _request, %AFCFrame{operation: @op_status}) do
    fail_and_close(state, Error.new(:invalid_frame, :invalid_status_payload))
  end

  # Strict OP_DATA: header_payload must be empty.
  defp handle_response(state, _request, %AFCFrame{operation: @op_data, header_payload: hdr})
       when hdr != <<>> do
    fail_and_close(state, Error.new(:invalid_frame, :unexpected_header_payload))
  end

  defp handle_response(
         state,
         {:read_dir, _path},
         %AFCFrame{operation: @op_data, header_payload: <<>>, data_payload: data}
       ) do
    case AFCFrame.decode_null_strings(data) do
      {:ok, entries} ->
        {%{state | pending: nil}, [{:reply, {:ok, strip_dot_entries(entries, [])}}]}

      {:error, err} ->
        fail_and_close(state, err)
    end
  end

  defp handle_response(
         state,
         {:file_info, _path},
         %AFCFrame{operation: @op_data, header_payload: <<>>, data_payload: data}
       ) do
    case AFCFrame.decode_kv_pairs(data) do
      {:ok, kv_map} ->
        {%{state | pending: nil}, [{:reply, {:ok, kv_map}}]}

      {:error, err} ->
        fail_and_close(state, err)
    end
  end

  defp handle_response(
         state,
         {:file_read, _handle, _size},
         %AFCFrame{operation: @op_data, header_payload: <<>>, data_payload: <<>>}
       ) do
    {%{state | pending: nil}, [{:reply, :eof}]}
  end

  defp handle_response(
         state,
         {:file_read, _handle, size},
         %AFCFrame{operation: @op_data, header_payload: <<>>, data_payload: data}
       )
       when byte_size(data) <= size do
    {%{state | pending: nil}, [{:reply, {:ok, data}}]}
  end

  defp handle_response(
         state,
         {:file_read, _handle, _size},
         %AFCFrame{operation: @op_data, header_payload: <<>>, data_payload: _data}
       ) do
    fail_and_close(state, Error.new(:invalid_frame, :read_reply_too_large))
  end

  defp handle_response(
         state,
         {:file_open_ro, _path},
         %AFCFrame{
           operation: @op_file_open_res,
           header_payload: <<handle::unsigned-little-64>>,
           data_payload: <<>>
         }
       ) do
    {%{state | pending: nil}, [{:reply, {:ok, handle}}]}
  end

  defp handle_response(state, {:file_open_ro, _path}, %AFCFrame{operation: @op_file_open_res}) do
    fail_and_close(state, Error.new(:invalid_frame, :invalid_file_open_response))
  end

  defp handle_response(state, _request, %AFCFrame{operation: op}) do
    fail_and_close(state, Error.new(:invalid_frame, {:unexpected_afc_operation, op}))
  end

  defp handle_ok_status(state, {:file_close, _handle}) do
    {%{state | pending: nil}, [{:reply, :ok}]}
  end

  # Real `afcd` may signal EOF on OP_FILE_READ with either empty OP_DATA or OP_STATUS(0).
  defp handle_ok_status(state, {:file_read, _handle, _size}) do
    {%{state | pending: nil}, [{:reply, :eof}]}
  end

  defp handle_ok_status(state, _request) do
    fail_and_close(state, Error.new(:invalid_frame, {:unexpected_afc_operation, @op_status}))
  end

  # ---------------------------------------------------------------------------
  # Helpers
  # ---------------------------------------------------------------------------

  defp strip_dot_entries([], acc), do: :lists.reverse(acc)
  defp strip_dot_entries(["." | rest], acc), do: strip_dot_entries(rest, acc)
  defp strip_dot_entries([".." | rest], acc), do: strip_dot_entries(rest, acc)
  defp strip_dot_entries([entry | rest], acc), do: strip_dot_entries(rest, [entry | acc])

  defp fail_and_close(%__MODULE__{pending: nil} = state, _err) do
    {closed(state), [:close]}
  end

  defp fail_and_close(%__MODULE__{} = state, err) do
    {closed(state), [{:reply, {:error, err}}, :close]}
  end

  defp closed(state) do
    %{state | phase: :closed, pending: nil}
  end
end
