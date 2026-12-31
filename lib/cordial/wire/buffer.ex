defmodule Cordial.Wire.Buffer do
  @moduledoc """
  Pure incremental TCP chunk accumulator for `:mux`, `:length`, `:null`, and
  `:afc` wire framing formats.

  Feeding `a <> b` produces the exact same extracted frames and remaining buffer
  (or extracted prefix frames and trailing framing error) as feeding `a` followed
  by `b`.
  """

  alias Cordial.Error
  alias Cordial.Wire.{AFCFrame, LengthFrame, MuxFrame, NullFrame}

  @type format :: :mux | :length | :null | :afc

  @type t :: %__MODULE__{
          format: format(),
          data: binary(),
          max_frame_size: non_neg_integer()
        }

  @default_max_frame_size 16 * 1024 * 1024

  defstruct format: :length,
            data: <<>>,
            max_frame_size: @default_max_frame_size

  @doc """
  Creates a new buffer for the given framing format (`:mux`, `:length`,
  `:null`, or `:afc`).
  """
  @spec new(format(), non_neg_integer()) :: t()
  def new(format, max_frame_size \\ @default_max_frame_size)
      when format in [:mux, :length, :null, :afc] and is_integer(max_frame_size) and
             max_frame_size >= 0 do
    %__MODULE__{format: format, data: <<>>, max_frame_size: max_frame_size}
  end

  @doc """
  Appends `chunk` to `buffer` and extracts all complete frames in arrival order.

  Returns `{:ok, frames, next_buffer}` when no framing error occurs, or
  `{:error, prefix_frames, error}` when a later framing header or delimiter in
  the stream is invalid, preserving all complete frames extracted before the
  error in arrival order.
  """
  @spec feed(t(), binary()) :: {:ok, [term()], t()} | {:error, [term()], Error.t()}
  def feed(%__MODULE__{format: format, data: data, max_frame_size: max} = buf, chunk)
      when format in [:mux, :length, :null, :afc] and is_binary(data) and is_binary(chunk) do
    combined = <<data::binary, chunk::binary>>

    case drain(format, combined, max, []) do
      {:ok, rev_frames, rest} ->
        {:ok, :lists.reverse(rev_frames), %{buf | data: rest}}

      {:error, rev_frames, err} ->
        {:error, :lists.reverse(rev_frames), err}
    end
  end

  def feed(_buf, _chunk) do
    {:error, [], Error.new(:invalid_frame, :invalid_input)}
  end

  @doc """
  Like `feed/2`, but passes each extracted frame through `decode_frame`,
  stopping at the first frame it rejects.

  Returns `{:ok, messages, next_buffer}`, or `{:error, prefix_messages, error}`
  where `error` is the first failure in arrival order (a rejected frame or a
  framing error after the last complete frame).
  """
  @spec feed_decoded(t(), binary(), (term() -> {:ok, term()} | {:error, Error.t()})) ::
          {:ok, [term()], t()} | {:error, [term()], Error.t()}
  def feed_decoded(buf, chunk, decode_frame) when is_function(decode_frame, 1) do
    case feed(buf, chunk) do
      {:ok, frames, next} ->
        case decode_all(frames, decode_frame, []) do
          {:ok, messages} -> {:ok, messages, next}
          {:error, _messages, _err} = error -> error
        end

      {:error, frames, err} ->
        case decode_all(frames, decode_frame, []) do
          {:ok, messages} -> {:error, messages, err}
          {:error, _messages, _err} = error -> error
        end
    end
  end

  defp decode_all([], _decode_frame, acc), do: {:ok, :lists.reverse(acc)}

  defp decode_all([frame | rest], decode_frame, acc) do
    case decode_frame.(frame) do
      {:ok, message} -> decode_all(rest, decode_frame, [message | acc])
      {:error, err} -> {:error, :lists.reverse(acc), err}
    end
  end

  defp drain(format, data, max, acc) do
    case take_one(format, data, max) do
      {:ok, frame, rest} -> drain(format, rest, max, [frame | acc])
      {:more, rest} -> {:ok, acc, rest}
      {:error, err} -> {:error, acc, err}
    end
  end

  defp take_one(:mux, data, max), do: MuxFrame.take_raw(data, max)
  defp take_one(:length, data, max), do: LengthFrame.take_raw(data, max)
  defp take_one(:null, data, max), do: NullFrame.take_raw(data, max)
  defp take_one(:afc, data, max), do: AFCFrame.take_raw(data, max)
end
