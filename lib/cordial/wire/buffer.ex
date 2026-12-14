defmodule Cordial.Wire.Buffer do
  @moduledoc """
  Pure incremental TCP chunk accumulator for `:mux`, `:length`, and `:null`
  wire framing formats.

  Feeding `a <> b` produces the exact same frames and remaining buffer (or
  error) as feeding `a` followed by `b`.
  """

  alias Cordial.Error
  alias Cordial.Wire.{LengthFrame, MuxFrame, NullFrame}

  @type format :: :mux | :length | :null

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
  Creates a new buffer for the given framing format (`:mux`, `:length`, or `:null`).
  """
  @spec new(format(), non_neg_integer()) :: t()
  def new(format, max_frame_size \\ @default_max_frame_size)
      when format in [:mux, :length, :null] and is_integer(max_frame_size) and max_frame_size >= 0 do
    %__MODULE__{format: format, data: <<>>, max_frame_size: max_frame_size}
  end

  @doc """
  Appends `chunk` to `buffer` and extracts all complete frames in arrival order.
  """
  @spec feed(t(), binary()) :: {:ok, [term()], t()} | {:error, Error.t()}
  def feed(%__MODULE__{format: format, data: data, max_frame_size: max} = buf, chunk)
      when format in [:mux, :length, :null] and is_binary(data) and is_binary(chunk) do
    combined = <<data::binary, chunk::binary>>

    case drain(format, combined, max, []) do
      {:ok, rev_frames, rest} ->
        {:ok, :lists.reverse(rev_frames), %{buf | data: rest}}

      {:error, _} = error ->
        error
    end
  end

  def feed(_buf, _chunk) do
    {:error, Error.new(:invalid_frame, :invalid_input)}
  end

  defp drain(format, data, max, acc) do
    case take_one(format, data, max) do
      {:ok, frame, rest} -> drain(format, rest, max, [frame | acc])
      {:more, rest} -> {:ok, acc, rest}
      {:error, _} = error -> error
    end
  end

  defp take_one(:mux, data, max), do: MuxFrame.take_raw(data, max)
  defp take_one(:length, data, max), do: LengthFrame.take_raw(data, max)
  defp take_one(:null, data, max), do: NullFrame.take_raw(data, max)
end
