defmodule Cordial.Channel do
  @moduledoc """
  Transport-agnostic connection channel wrapping `{transport, socket, ssl?}`.

  Callers and service clients interact with `%Cordial.Channel{}` uniformly
  regardless of whether the underlying socket is plaintext `:gen_tcp`,
  TLS-upgraded `:ssl`, or an in-memory test transport.

  In addition to raw byte and socket operations, `Cordial.Channel` provides
  4-byte big-endian length-prefixed Apple Property List helpers (`send_plist/2`,
  `recv_plist/2`, `request_plist/3`) shared by `lockdownd` and most iOS device
  services.

  Transport failures are returned as `{:error, %Cordial.Error{}}`. Passing
  something other than a `%Cordial.Channel{}`, or an invalid length or timeout,
  is a programming error and raises.
  """

  alias Cordial.{Deadline, Error, Transport}
  alias Cordial.Wire.LengthFrame

  @header_size 4
  @default_timeout 5_000
  @default_max_frame_size 16 * 1024 * 1024

  defguardp is_timeout(timeout)
            when timeout == :infinity or (is_integer(timeout) and timeout >= 0)

  @type t :: %__MODULE__{
          transport: module(),
          socket: Cordial.Transport.socket(),
          ssl?: boolean()
        }

  @enforce_keys [:transport, :socket]
  defstruct [:transport, :socket, ssl?: false]

  @doc """
  Wraps a `{transport, socket}` pair into a `%Cordial.Channel{}`.
  """
  @spec new(module(), Cordial.Transport.socket(), boolean()) :: t()
  def new(transport, socket, ssl? \\ false)
      when is_atom(transport) and transport != nil and is_boolean(ssl?) do
    %__MODULE__{transport: transport, socket: socket, ssl?: ssl?}
  end

  # ---------------------------------------------------------------------------
  # Raw byte / socket operations
  # ---------------------------------------------------------------------------

  @doc """
  Sends `payload` over `channel` within `timeout`.
  """
  @spec send(t(), iodata(), timeout()) :: :ok | {:error, Error.t()}
  def send(channel, payload, timeout \\ :infinity)

  def send(%__MODULE__{transport: transport, socket: socket}, payload, timeout)
      when is_timeout(timeout) do
    transport.send(socket, payload, timeout) |> normalize()
  end

  @doc """
  Receives `length` bytes from a passive-mode `channel` within `timeout`.

  When `length` is `0`, returns all currently available bytes. When `length > 0`,
  blocks until exactly `length` bytes arrive or an error/timeout occurs.
  """
  @spec recv(t(), non_neg_integer(), timeout()) :: {:ok, binary()} | {:error, Error.t()}
  def recv(channel, length, timeout \\ :infinity)

  def recv(%__MODULE__{transport: transport, socket: socket}, length, timeout)
      when is_integer(length) and length >= 0 and is_timeout(timeout) do
    transport.recv(socket, length, timeout) |> normalize()
  end

  @doc """
  Applies transport options (such as `active: false`, `active: :once`, or
  `active: true`) to `channel`.
  """
  @spec setopts(t(), keyword()) :: :ok | {:error, Error.t()}
  def setopts(%__MODULE__{transport: transport, socket: socket}, opts) do
    transport.setopts(socket, opts) |> normalize()
  end

  @doc """
  Transfers ownership of `channel`'s underlying socket to `pid`.
  """
  @spec controlling_process(t(), pid()) :: :ok | {:error, Error.t()}
  def controlling_process(%__MODULE__{transport: transport, socket: socket}, pid) do
    transport.controlling_process(socket, pid) |> normalize()
  end

  @doc """
  Classifies an incoming process mailbox message `msg` for `channel` into
  `{:data, binary()}`, `:closed`, `{:error, %Cordial.Error{}}`, or `:ignore`.
  """
  @spec handle_msg(t(), term()) ::
          {:data, binary()} | :closed | {:error, Error.t()} | :ignore
  def handle_msg(%__MODULE__{transport: transport, socket: socket}, msg) do
    case transport.handle_msg(msg, socket) do
      {:error, reason} -> {:error, Error.from_reason(reason)}
      data_closed_or_ignore -> data_closed_or_ignore
    end
  end

  @doc """
  Closes the underlying socket. Repeated calls are safe.

  `timeout` is the budget in milliseconds for waiting for the peer. TLS
  shutdown waits for at most 50 ms (the default), even with `:infinity`.
  Use `0` to close without waiting.
  """
  @spec close(t(), timeout()) :: :ok
  def close(
        %__MODULE__{transport: transport, socket: socket},
        timeout \\ Transport.default_close_timeout()
      )
      when is_timeout(timeout) do
    :ok = Transport.close(transport, socket, timeout)
  end

  @doc false
  # Setup transfers ownership only on success. Preserve the original failure
  # even if a custom transport also raises while closing the socket.
  def close_on_error(channel, setup) do
    setup.()
  catch
    kind, reason ->
      best_effort_close(channel)
      :erlang.raise(kind, reason, __STACKTRACE__)
  else
    {:ok, _} = success ->
      success

    error ->
      best_effort_close(channel)
      error
  end

  defp best_effort_close(channel) do
    close(channel)
  catch
    _, _ -> :ok
  end

  # ---------------------------------------------------------------------------
  # 4-byte BE length-prefixed plist helpers
  # ---------------------------------------------------------------------------

  @doc """
  Encodes `term` as an XML Apple Property List with a 4-byte big-endian length
  prefix and sends it over `channel`.
  """
  @spec send_plist(t(), term()) :: :ok | {:error, Error.t()}
  def send_plist(%__MODULE__{} = channel, term) do
    with {:ok, frame} <- LengthFrame.encode_plist(term) do
      __MODULE__.send(channel, frame)
    end
  end

  @doc """
  Receives and decodes a single 4-byte big-endian length-prefixed Apple Property
  List frame (XML or binary `bplist00`) from a passive-mode `channel`.

  A timeout while waiting for the 4-byte length header leaves the channel open
  so standalone reads can be retried. Once the 4-byte header has been consumed,
  rejecting an oversized length header
  (`{:error, %Cordial.Error{reason: :invalid_frame, detail: :frame_too_large}}`)
  or failing while reading the payload (including a mid-frame timeout, which
  returns `{:error, %Cordial.Error{reason: :timeout, detail: :partial_frame}}`)
  closes the channel to prevent unread payload bytes from desynchronizing
  subsequent reads.
  """
  @spec recv_plist(t(), timeout()) :: {:ok, term()} | {:error, Error.t()}
  def recv_plist(channel, timeout \\ @default_timeout)

  def recv_plist(%__MODULE__{} = channel, timeout) when is_timeout(timeout) do
    do_recv_plist(channel, Deadline.new(timeout), false)
  end

  @doc """
  Sends `term` as a 4-byte length-prefixed plist and waits for a single
  length-prefixed plist reply within `timeout`.

  The `timeout` budget covers both sending the encoded request and receiving
  the reply. If sending the request or waiting for the reply times out, the
  channel is closed before returning
  `{:error, %Cordial.Error{reason: :timeout}}` (or
  `{:error, %Cordial.Error{reason: :timeout, detail: :partial_frame}}` on a
  mid-frame reply timeout) so partially written requests or late replies cannot
  desynchronize subsequent requests. Oversized reply headers and mid-frame
  payload receive errors likewise close the channel.
  """
  @spec request_plist(t(), term(), timeout()) :: {:ok, term()} | {:error, Error.t()}
  def request_plist(channel, term, timeout \\ @default_timeout)

  def request_plist(%__MODULE__{} = channel, term, timeout) when is_timeout(timeout) do
    deadline = Deadline.new(timeout)

    with {:ok, frame} <- LengthFrame.encode_plist(term),
         {:ok, send_timeout} <- request_send_timeout(timeout, deadline),
         :ok <- send_request_frame(channel, frame, send_timeout, deadline) do
      do_recv_plist(channel, deadline, true)
    end
  end

  # ---------------------------------------------------------------------------
  # Helpers
  # ---------------------------------------------------------------------------

  defp normalize(:ok), do: :ok
  defp normalize({:ok, _data} = ok), do: ok
  defp normalize({:error, reason}), do: {:error, Error.from_reason(reason)}

  # A zero timeout still attempts the send; otherwise an exhausted budget
  # (spent while encoding) times out before writing anything.
  defp request_send_timeout(0, _deadline), do: {:ok, 0}

  defp request_send_timeout(_timeout, deadline) do
    case Deadline.remaining(deadline) do
      0 -> {:error, Error.new(:timeout)}
      remaining -> {:ok, remaining}
    end
  end

  defp send_request_frame(channel, frame, timeout, deadline) do
    case __MODULE__.send(channel, frame, timeout) do
      {:error, %Error{reason: :timeout}} = err ->
        :ok = close(channel, Deadline.remaining(deadline))
        err

      other ->
        other
    end
  end

  defp do_recv_plist(channel, deadline, close_on_header_timeout?) do
    with {:ok, <<size::unsigned-big-32>>} <-
           recv_header(channel, deadline, close_on_header_timeout?),
         :ok <- check_frame_size(channel, size, deadline),
         {:ok, payload} <- recv_exact_payload(channel, size, deadline) do
      LengthFrame.decode_raw_plist(payload)
    end
  end

  defp recv_header(channel, deadline, close_on_timeout?) do
    case recv(channel, @header_size, Deadline.remaining(deadline)) do
      {:error, %Error{reason: :timeout}} = err when close_on_timeout? ->
        :ok = close(channel, Deadline.remaining(deadline))
        err

      other ->
        other
    end
  end

  defp check_frame_size(channel, size, deadline) when size > @default_max_frame_size do
    :ok = close(channel, Deadline.remaining(deadline))
    {:error, Error.new(:invalid_frame, :frame_too_large)}
  end

  defp check_frame_size(_channel, _size, _deadline), do: :ok

  # Avoid calling recv(channel, 0, ...) when size == 0, because length 0 means
  # "read all available bytes" on :gen_tcp / :ssl rather than reading 0 bytes.
  # Once the 4-byte length header has been consumed, any payload receive error
  # leaves the stream out of frame alignment, so close the channel to prevent
  # callers from misinterpreting unread payload bytes as the next frame header.
  defp recv_exact_payload(_channel, 0, _deadline), do: {:ok, <<>>}

  defp recv_exact_payload(channel, size, deadline) when size > 0 do
    case recv(channel, size, Deadline.remaining(deadline)) do
      {:ok, payload} ->
        {:ok, payload}

      {:error, %Error{reason: :timeout}} ->
        :ok = close(channel, Deadline.remaining(deadline))
        {:error, Error.new(:timeout, :partial_frame)}

      {:error, _} = err ->
        :ok = close(channel, Deadline.remaining(deadline))
        err
    end
  end
end
