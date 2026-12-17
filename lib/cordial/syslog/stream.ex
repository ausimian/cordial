defmodule Cordial.Syslog.Stream do
  @moduledoc """
  Lazy `Enumerable` handle returned by `Cordial.Syslog.stream/2`.

  Enumerating this struct pulls NUL-delimited syslog entries from the underlying
  `Cordial.Channel` and closes the channel automatically when enumeration
  reaches EOF, halts early (including immediate `{:halt, acc}` reductions such
  as `Enum.zip([], stream)`), or raises an error.

  Because `Cordial.Syslog.stream/2` opens `com.apple.syslog_relay` eagerly so
  connection and `StartService` errors surface up front, call
  `Cordial.Syslog.close/1` (for example in an `after` block) whenever a stream
  may be discarded without starting enumeration — including
  `Enum.take(stream, 0)` (which returns `[]`) and `Stream.take(stream, 0)`
  (which returns an empty stream), neither of which invokes
  `Enumerable.reduce/3` on the stream.
  """

  alias Cordial.{Channel, Error}
  alias Cordial.Wire.Buffer

  @type t :: %__MODULE__{
          channel: Channel.t(),
          max_frame_size: non_neg_integer(),
          recv_timeout: timeout(),
          closed: :atomics.atomics_ref()
        }

  @enforce_keys [:channel, :max_frame_size, :recv_timeout, :closed]
  defstruct [:channel, :max_frame_size, :recv_timeout, :closed]

  @doc false
  @spec new(Channel.t(), non_neg_integer(), timeout()) :: t()
  def new(%Channel{} = channel, max_frame_size, recv_timeout) do
    %__MODULE__{
      channel: channel,
      max_frame_size: max_frame_size,
      recv_timeout: recv_timeout,
      closed: :atomics.new(1, signed: false)
    }
  end

  @doc """
  Closes the underlying `Cordial.Channel` for `stream`.

  Idempotent: the underlying channel is closed at most once, even if called
  multiple times or after enumeration has already completed.
  """
  @spec close(t()) :: :ok
  def close(%__MODULE__{channel: channel, closed: closed}) do
    if :atomics.compare_exchange(closed, 1, 0, 1) == :ok do
      :ok = Channel.close(channel)
    end

    :ok
  end

  @doc false
  def reduce(%__MODULE__{} = stream, acc, fun) do
    stream
    |> to_resource()
    |> Enumerable.reduce(acc, fun)
  end

  defp to_resource(
         %__MODULE__{
           channel: channel,
           max_frame_size: max_frame_size,
           recv_timeout: recv_timeout,
           closed: closed
         } = stream
       ) do
    Stream.resource(
      fn -> {:open, channel, Buffer.new(:null, max_frame_size), closed} end,
      fn
        {:open, ch, buf, closed_ref} ->
          pull_entries(ch, buf, recv_timeout, closed_ref)

        {:pending_error, %Error{} = err, closed_ref} = state ->
          if :atomics.get(closed_ref, 1) == 1 do
            {:halt, state}
          else
            raise err
          end
      end,
      fn _state -> close(stream) end
    )
  end

  defp pull_entries(channel, buffer, recv_timeout, closed_ref) do
    if :atomics.get(closed_ref, 1) == 1 do
      {:halt, {:open, channel, buffer, closed_ref}}
    else
      recv_and_feed_entries(channel, buffer, recv_timeout, closed_ref)
    end
  end

  defp recv_and_feed_entries(channel, buffer, recv_timeout, closed_ref) do
    case Channel.recv(channel, 0, recv_timeout) do
      {:ok, chunk} ->
        feed_chunk_entries(channel, buffer, chunk, recv_timeout, closed_ref)

      {:error, %Error{reason: :closed}} ->
        {:halt, {:open, channel, buffer, closed_ref}}

      {:error, %Error{} = err} ->
        raise err
    end
  end

  defp feed_chunk_entries(channel, buffer, chunk, recv_timeout, closed_ref) do
    case Buffer.feed(buffer, chunk) do
      {:ok, [], next_buffer} ->
        pull_entries(channel, next_buffer, recv_timeout, closed_ref)

      {:ok, entries, next_buffer} ->
        {entries, {:open, channel, next_buffer, closed_ref}}

      {:error, [], %Error{} = err} ->
        raise err

      {:error, entries, %Error{} = err} ->
        {entries, {:pending_error, err, closed_ref}}
    end
  end
end

defimpl Enumerable, for: Cordial.Syslog.Stream do
  use Cordial.Boundary, classify_to: Cordial

  def count(_stream), do: {:error, __MODULE__}
  def member?(_stream, _value), do: {:error, __MODULE__}
  def slice(_stream), do: {:error, __MODULE__}

  def reduce(%Cordial.Syslog.Stream{} = stream, acc, fun) do
    Cordial.Syslog.Stream.reduce(stream, acc, fun)
  end
end
