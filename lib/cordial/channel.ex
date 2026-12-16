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
  """

  alias Cordial.Error
  alias Cordial.Transport.Socket
  alias Cordial.Wire.LengthFrame

  @header_size 4
  @default_timeout 5_000
  @default_max_frame_size 16 * 1024 * 1024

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
  Sends `payload` over `channel`.
  """
  @spec send(t(), iodata()) :: :ok | {:error, Error.t()}
  def send(%__MODULE__{transport: transport, socket: socket}, payload)
      when is_atom(transport) and transport != nil do
    case transport.send(socket, payload) do
      :ok -> :ok
      {:error, reason} -> {:error, normalize_error(reason)}
    end
  end

  def send(_invalid, _payload) do
    {:error, Error.new(:transport_error, :invalid_channel)}
  end

  @doc """
  Receives `length` bytes from a passive-mode `channel` within `timeout`.

  When `length` is `0`, returns all currently available bytes. When `length > 0`,
  blocks until exactly `length` bytes arrive or an error/timeout occurs.
  """
  @spec recv(t(), non_neg_integer(), timeout()) :: {:ok, binary()} | {:error, Error.t()}
  def recv(channel, length, timeout \\ :infinity)

  def recv(%__MODULE__{transport: transport, socket: socket}, length, timeout)
      when is_atom(transport) and transport != nil and
             is_integer(length) and length >= 0 and
             (timeout == :infinity or (is_integer(timeout) and timeout >= 0)) do
    case transport.recv(socket, length, timeout) do
      {:ok, data} -> {:ok, data}
      {:error, reason} -> {:error, normalize_error(reason)}
    end
  end

  def recv(%__MODULE__{transport: transport}, _length, _timeout)
      when is_atom(transport) and transport != nil do
    {:error, Error.new(:transport_error, :einval)}
  end

  def recv(_invalid, _length, _timeout) do
    {:error, Error.new(:transport_error, :invalid_channel)}
  end

  @doc """
  Applies transport options (such as `active: false`, `active: :once`, or
  `active: true`) to `channel`.
  """
  @spec setopts(t(), keyword()) :: :ok | {:error, Error.t()}
  def setopts(%__MODULE__{transport: transport, socket: socket}, opts)
      when is_atom(transport) and transport != nil do
    case transport.setopts(socket, opts) do
      :ok -> :ok
      {:error, reason} -> {:error, normalize_error(reason)}
    end
  end

  def setopts(_invalid, _opts) do
    {:error, Error.new(:transport_error, :invalid_channel)}
  end

  @doc """
  Transfers ownership of `channel`'s underlying socket to `pid`.
  """
  @spec controlling_process(t(), pid()) :: :ok | {:error, Error.t()}
  def controlling_process(%__MODULE__{transport: transport, socket: socket}, pid)
      when is_atom(transport) and transport != nil do
    case transport.controlling_process(socket, pid) do
      :ok -> :ok
      {:error, reason} -> {:error, normalize_error(reason)}
    end
  end

  def controlling_process(_invalid, _pid) do
    {:error, Error.new(:transport_error, :invalid_channel)}
  end

  @doc """
  Classifies an incoming process mailbox message `msg` for `channel` into
  `{:data, binary()}`, `:closed`, `{:error, %Cordial.Error{}}`, or `:ignore`.
  """
  @spec handle_msg(t(), term()) ::
          {:data, binary()} | :closed | {:error, Error.t()} | :ignore
  def handle_msg(%__MODULE__{transport: transport, socket: socket}, msg)
      when is_atom(transport) and transport != nil do
    case transport.handle_msg(msg, socket) do
      {:data, data} -> {:data, data}
      :closed -> :closed
      {:error, reason} -> {:error, normalize_error(reason)}
      :ignore -> :ignore
    end
  end

  def handle_msg(_invalid, _msg), do: :ignore

  @doc """
  Closes `channel`'s underlying socket. Idempotent on already-closed channels.
  """
  @spec close(t()) :: :ok
  def close(%__MODULE__{transport: transport, socket: socket})
      when is_atom(transport) and transport != nil do
    :ok = transport.close(socket)
    :ok
  end

  def close(_invalid), do: :ok

  # ---------------------------------------------------------------------------
  # 4-byte BE length-prefixed plist helpers
  # ---------------------------------------------------------------------------

  @doc """
  Encodes `term` as an XML Apple Property List with a 4-byte big-endian length
  prefix and sends it over `channel`.
  """
  @spec send_plist(t(), term()) :: :ok | {:error, Error.t()}
  def send_plist(%__MODULE__{transport: transport} = channel, term)
      when is_atom(transport) and transport != nil do
    with {:ok, frame} <- LengthFrame.encode_plist(term) do
      __MODULE__.send(channel, frame)
    end
  end

  def send_plist(_invalid, _term) do
    {:error, Error.new(:transport_error, :invalid_channel)}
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

  def recv_plist(%__MODULE__{transport: transport} = channel, timeout)
      when is_atom(transport) and transport != nil and
             (timeout == :infinity or (is_integer(timeout) and timeout >= 0)) do
    do_recv_plist(channel, make_deadline(timeout), false)
  end

  def recv_plist(%__MODULE__{transport: transport}, timeout)
      when is_atom(transport) and transport != nil do
    {:error, Error.new(:invalid_option, {:timeout, timeout})}
  end

  def recv_plist(_invalid, _timeout) do
    {:error, Error.new(:transport_error, :invalid_channel)}
  end

  @doc """
  Sends `term` as a 4-byte length-prefixed plist and waits for a single
  length-prefixed plist reply within `timeout`.

  The `timeout` budget covers both sending the encoded request (when backed by
  `Cordial.Transport.Socket`) and receiving the reply. If sending the request
  or waiting for the reply times out, the channel is closed before returning
  `{:error, %Cordial.Error{reason: :timeout}}` (or
  `{:error, %Cordial.Error{reason: :timeout, detail: :partial_frame}}` on a
  mid-frame reply timeout) so partially written requests or late replies cannot
  desynchronize subsequent requests. Oversized reply headers and mid-frame
  payload receive errors likewise close the channel.
  """
  @spec request_plist(t(), term(), timeout()) :: {:ok, term()} | {:error, Error.t()}
  def request_plist(channel, term, timeout \\ @default_timeout)

  def request_plist(%__MODULE__{transport: transport} = channel, term, timeout)
      when is_atom(transport) and transport != nil and
             (timeout == :infinity or (is_integer(timeout) and timeout >= 0)) do
    deadline = make_deadline(timeout)

    with {:ok, frame} <- LengthFrame.encode_plist(term),
         {:ok, send_timeout} <- request_send_timeout(timeout, deadline),
         :ok <- send_request_frame(channel, frame, send_timeout) do
      do_recv_plist(channel, deadline, true)
    end
  end

  def request_plist(%__MODULE__{transport: transport}, _term, timeout)
      when is_atom(transport) and transport != nil do
    {:error, Error.new(:invalid_option, {:timeout, timeout})}
  end

  def request_plist(_invalid, _term, _timeout) do
    {:error, Error.new(:transport_error, :invalid_channel)}
  end

  # ---------------------------------------------------------------------------
  # Helpers
  # ---------------------------------------------------------------------------

  defp request_send_timeout(0, _deadline), do: {:ok, 0}
  defp request_send_timeout(:infinity, _deadline), do: {:ok, :infinity}

  defp request_send_timeout(_timeout, deadline) do
    case remaining_timeout(deadline) do
      0 -> {:error, Error.new(:timeout)}
      remaining -> {:ok, remaining}
    end
  end

  defp send_request_frame(
         %__MODULE__{transport: Socket, socket: socket} = channel,
         frame,
         timeout
       ) do
    case Socket.send(socket, frame, timeout) do
      :ok ->
        :ok

      {:error, %Error{reason: :timeout}} = err ->
        :ok = close(channel)
        err

      {:error, reason} ->
        {:error, normalize_error(reason)}
    end
  end

  defp send_request_frame(channel, frame, _timeout) do
    case __MODULE__.send(channel, frame) do
      :ok ->
        :ok

      {:error, %Error{reason: :timeout}} = err ->
        :ok = close(channel)
        err

      {:error, _} = err ->
        err
    end
  end

  defp do_recv_plist(channel, deadline, close_on_header_timeout?) do
    with {:ok, <<size::unsigned-big-32>>} <-
           recv_header(channel, remaining_timeout(deadline), close_on_header_timeout?),
         :ok <- check_frame_size(channel, size),
         {:ok, payload} <- recv_exact_payload(channel, size, deadline) do
      LengthFrame.decode_raw_plist(payload)
    end
  end

  defp recv_header(channel, timeout, close_on_timeout?) do
    case recv(channel, @header_size, timeout) do
      {:error, %Error{reason: :timeout}} = err when close_on_timeout? ->
        :ok = close(channel)
        err

      other ->
        other
    end
  end

  defp check_frame_size(channel, size) when size > @default_max_frame_size do
    :ok = close(channel)
    {:error, Error.new(:invalid_frame, :frame_too_large)}
  end

  defp check_frame_size(_channel, _size), do: :ok

  # Avoid calling recv(channel, 0, ...) when size == 0, because length 0 means
  # "read all available bytes" on :gen_tcp / :ssl rather than reading 0 bytes.
  # Once the 4-byte length header has been consumed, any payload receive error
  # leaves the stream out of frame alignment, so close the channel to prevent
  # callers from misinterpreting unread payload bytes as the next frame header.
  defp recv_exact_payload(_channel, 0, _deadline), do: {:ok, <<>>}

  defp recv_exact_payload(channel, size, deadline) when size > 0 do
    case recv(channel, size, remaining_timeout(deadline)) do
      {:ok, payload} ->
        {:ok, payload}

      {:error, %Error{reason: :timeout}} ->
        :ok = close(channel)
        {:error, Error.new(:timeout, :partial_frame)}

      {:error, _} = err ->
        :ok = close(channel)
        err
    end
  end

  defp make_deadline(:infinity), do: :infinity
  defp make_deadline(timeout), do: System.monotonic_time(:millisecond) + timeout

  defp remaining_timeout(:infinity), do: :infinity

  defp remaining_timeout(deadline) do
    max(deadline - System.monotonic_time(:millisecond), 0)
  end

  defp normalize_error(:closed), do: Error.new(:closed)
  defp normalize_error(:timeout), do: Error.new(:timeout)
  defp normalize_error(%Error{} = err), do: err
  defp normalize_error(reason), do: Error.new(:transport_error, reason)
end
