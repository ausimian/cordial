defmodule Cordial.AFC do
  @moduledoc """
  Read-only Apple File Conduit (`com.apple.afc`) client over a caller-owned
  `Cordial.Channel`.

  A `Cordial.AFC` value wraps a passive `%Cordial.Channel{}` owned by the
  calling process, with no background worker process. Use it from one process
  at a time, or transfer ownership with `controlling_process/2`.

  ## Constructors

    * `with_client/3` — opens an AFC service via `Cordial.with_service/4`,
      yields a `Cordial.AFC` client to the callback, and closes the channel on
      return, `raise`, `throw`, or `exit`. A borrowed `Cordial.Session` stays
      open.
    * `open/2` — opens an AFC service via `Cordial.open_service/3` and returns
      `{:ok, afc}`. Close it with `close/2` when done.
    * `from_channel/2` — wraps any passive `%Cordial.Channel{}` locally without
      performing I/O. Use this after a protocol-upgraded service handshake such
      as `com.apple.mobile.house_arrest` (`VendContainer` / `VendDocuments` via
      `Cordial.Channel.request_plist/3`), or over a custom/RSD channel.

  ## Service & Option Rules

  `open/2` and `with_client/3` accept any `Cordial.target()` (`%Cordial.Device{}`,
  UDID, or borrowed `Cordial.Session`) and default `:service` to
  `"com.apple.afc"` (other AFC-speaking services such as `"com.apple.afc2"` or
  `"com.apple.crashreportcopymobile"` can be selected via `service:`). Passing
  a `%Cordial.Channel{}` to `open/2` or `with_client/3` raises `ArgumentError`;
  use `from_channel/2` instead so caller-owned channels are never closed
  implicitly.

  ## Protocol & Error Semantics

    * Recoverable `OP_STATUS` errors (`{:error, %Cordial.Error{reason: :afc_error}}`)
      leave the client open and reusable for subsequent requests.
    * Oversized whole-file reads (`{:error, %Cordial.Error{reason: :max_bytes_exceeded}}`)
      release the remote file handle cleanly and leave the client open.
    * A timeout that expires before writing anything returns
      `{:error, %Cordial.Error{reason: :timeout}}` and leaves the client open.
    * Transport failures, mid-flight timeouts, unsolicited bytes, malformed
      frames, or `packet_num` mismatches close the underlying channel so later
      calls return `{:error, %Cordial.Error{reason: :closed}}`.

  ## Example

      Cordial.AFC.with_client(device, fn afc ->
        with {:ok, entries} <- Cordial.AFC.list_dir(afc, "/"),
             {:ok, info} <- Cordial.AFC.stat(afc, "/DCIM") do
          {:ok, entries, info}
        end
      end)
  """

  alias Cordial.AFC.{File, FileInfo}
  alias Cordial.{Channel, Deadline, Error, Options}
  alias Cordial.Machine.AFC, as: Machine
  alias Cordial.Wire.AFCFrame

  @default_service "com.apple.afc"
  @default_timeout 5_000
  @default_max_frame_size 16 * 1024 * 1024
  @default_max_bytes 16 * 1024 * 1024
  # AFC allows one outstanding request, so small chunks spend most of a read
  # waiting on round trips, especially through a tunnel.
  @default_chunk_size 1024 * 1024
  @close_handle_timeout 2_000
  @max_u64 0xFFFF_FFFF_FFFF_FFFF

  @slot_packet_num 1
  @slot_closed 2

  @opaque t :: %__MODULE__{
            channel: Channel.t(),
            state: :atomics.atomics_ref(),
            max_frame_size: pos_integer()
          }

  @enforce_keys [:channel, :state, :max_frame_size]
  defstruct [:channel, :state, :max_frame_size]

  # ---------------------------------------------------------------------------
  # Lifecycle API
  # ---------------------------------------------------------------------------

  @doc """
  Wraps an existing passive `%Cordial.Channel{}` into a `Cordial.AFC` client
  without performing any I/O.

  Useful for protocol-upgraded AFC channels (such as
  `com.apple.mobile.house_arrest` after a `VendContainer` / `VendDocuments`
  plist exchange) or custom test/RSD channels.

  ## Options

    * `:max_frame_size` — maximum AFC packet size in bytes for both outbound
      requests and accepted replies (`40..0xFFFF_FFFF`, default 16 MiB). A
      value of `40` allows header-only frames only.
  """
  @spec from_channel(Channel.t(), keyword()) :: t()
  def from_channel(channel, opts \\ []) do
    opts = Options.validate!(opts, :afc_channel)

    unless match?(%Channel{}, channel),
      do: raise(ArgumentError, "expected a %Cordial.Channel{}")

    %__MODULE__{
      channel: channel,
      state: :atomics.new(2, signed: false),
      max_frame_size: Keyword.get(opts, :max_frame_size, @default_max_frame_size)
    }
  end

  @doc """
  Opens an AFC service on `target` (`%Cordial.Device{}`, UDID, or a
  `Cordial.Session`) via `Cordial.open_service/3` and returns a `Cordial.AFC`
  client.

  ## Options

    * `:service` — `lockdownd` service name (default `"com.apple.afc"`).
    * `:max_frame_size` — maximum AFC packet size in bytes for both outbound
      requests and accepted replies (`40..0xFFFF_FFFF`, default 16 MiB).
    * `:endpoint` — `usbmuxd` endpoint (default `{:local, "/var/run/usbmuxd"}`).
    * `:pair_record` — explicit pair record map or `%Cordial.Transport.PairRecord{}`.
    * `:timeout` — setup timeout in milliseconds or `:infinity` (default `5_000`).
    * `:transport` — optional `Cordial.Transport` module
      (default `Cordial.Transport.Socket`).
  """
  @spec open(Cordial.target(), keyword()) :: {:ok, t()} | {:error, Error.t()}
  def open(target, opts \\ []) do
    opts = Options.validate!(opts, :afc_open)
    service = Keyword.get(opts, :service, @default_service)
    channel_opts = Options.take(opts, :afc_channel)
    service_opts = Options.service_opts(opts)

    with {:ok, channel} <- Cordial.open_service(target, service, service_opts) do
      {:ok, from_channel(channel, channel_opts)}
    end
  end

  @doc """
  Opens an AFC service on `target` via `Cordial.with_service/4`, runs
  `fun.(afc)` in the calling process, and closes the channel when the callback
  finishes. A borrowed `Cordial.Session` stays open.

  Returns the callback result unchanged. Raises, throws, and exits propagate
  after cleanup. If setup fails, the callback is skipped and the error is
  returned.

  Does not accept `%Cordial.Channel{}`; use `from_channel/2` directly when
  wrapping a caller-owned channel.

  Accepts the same options as `open/2`. The `:timeout` budget covers setup
  only; pass `:timeout` separately to operations inside the callback.
  """
  @spec with_client(Cordial.target(), (t() -> result)) :: result | {:error, Error.t()}
        when result: term()
  @spec with_client(Cordial.target(), keyword(), (t() -> result)) ::
          result | {:error, Error.t()}
        when result: term()
  def with_client(target, opts \\ [], fun) when is_function(fun, 1) do
    opts = Options.validate!(opts, :afc_open)
    service = Keyword.get(opts, :service, @default_service)
    channel_opts = Options.take(opts, :afc_channel)
    service_opts = Options.service_opts(opts)

    Cordial.with_service(target, service, service_opts, fn channel ->
      afc = from_channel(channel, channel_opts)

      try do
        fun.(afc)
      after
        mark_closed(afc)
      end
    end)
  end

  @doc """
  Closes the underlying channel and marks `afc` closed. Repeated calls are
  safe and idempotent.
  """
  @spec close(t(), timeout()) :: :ok
  def close(afc, timeout \\ @default_timeout) do
    timeout = Options.timeout!(timeout)
    validate_client!(afc)
    mark_closed(afc)
    Channel.close(afc.channel, timeout)
  end

  @doc """
  Transfers ownership of `afc`'s underlying socket to `pid`, which becomes the
  only process that may use `afc`.

  Returns `{:error, %Cordial.Error{reason: :closed}}` if `afc` is already
  closed.
  """
  @spec controlling_process(t(), pid()) :: :ok | {:error, Error.t()}
  def controlling_process(afc, pid) when is_pid(pid) do
    validate_client!(afc)

    if closed?(afc) do
      {:error, Error.new(:closed)}
    else
      Channel.controlling_process(afc.channel, pid)
    end
  end

  @doc false
  @spec closed?(t()) :: boolean()
  def closed?(%__MODULE__{state: state}) do
    :atomics.get(state, @slot_closed) == 1
  end

  # ---------------------------------------------------------------------------
  # Read-Only AFC Operations
  # ---------------------------------------------------------------------------

  @doc """
  Lists directory entries at `path` (`OP_READ_DIR`), stripping `"."` and `".."`.

  ## Options

    * `:timeout` — request timeout in milliseconds or `:infinity` (default `5_000`).
  """
  @spec list_dir(t(), String.t(), keyword()) :: {:ok, [String.t()]} | {:error, Error.t()}
  def list_dir(afc, path, opts \\ []) do
    deadline = Deadline.new(Options.fetch_timeout!(opts, @default_timeout))
    validate_client!(afc)
    validate_path!(path)
    exchange(afc, {:read_dir, path}, deadline)
  end

  @doc """
  Reads file metadata at `path` (`OP_GET_FILE_INFO`), returning a
  `%Cordial.AFC.FileInfo{}`.

  ## Options

    * `:timeout` — request timeout in milliseconds or `:infinity` (default `5_000`).
  """
  @spec stat(t(), String.t(), keyword()) :: {:ok, FileInfo.t()} | {:error, Error.t()}
  def stat(afc, path, opts \\ []) do
    deadline = Deadline.new(Options.fetch_timeout!(opts, @default_timeout))
    validate_client!(afc)
    validate_path!(path)

    with {:ok, raw} <- exchange(afc, {:file_info, path}, deadline) do
      {:ok, FileInfo.from_raw(raw)}
    end
  end

  @doc """
  Opens `path` read-only (`OP_FILE_OPEN` with `AFC_FOPEN_RDONLY`), yields an
  opaque `Cordial.AFC.File` handle to `fun.(file)`, and guarantees cleanup in
  an `after` block.

  On return, early halt, error, `raise`, `throw`, or `exit`, the handle is
  marked closed locally and a best-effort `OP_FILE_CLOSE` (with a dedicated
  2-second timeout) is sent whenever `afc` is still open. Cleanup never masks
  the callback's result or exception; if `OP_FILE_CLOSE` itself times out or
  fails in flight, the underlying `afc` client is closed to prevent desync.

  ## Options

    * `:timeout` — open timeout in milliseconds or `:infinity` (default `5_000`).
  """
  @spec with_file(t(), String.t(), (File.t() -> result)) :: result | {:error, Error.t()}
        when result: term()
  @spec with_file(t(), String.t(), keyword(), (File.t() -> result)) ::
          result | {:error, Error.t()}
        when result: term()
  def with_file(afc, path, opts \\ [], fun) when is_function(fun, 1) do
    deadline = Deadline.new(Options.fetch_timeout!(opts, @default_timeout))
    validate_client!(afc)
    validate_path!(path)

    with {:ok, handle} <- exchange(afc, {:file_open_ro, path}, deadline) do
      file = File.new(afc, handle, :read)

      try do
        fun.(file)
      after
        close_file_handle(file)
      end
    end
  end

  @doc """
  Reads up to `max_bytes` from an open `Cordial.AFC.File` handle
  (`OP_FILE_READ`).

  Requests are clamped to `max(max_frame_size - 40, 1)` bytes so a large
  `max_bytes` does not invite a `:frame_too_large` reply. Returns
  `{:ok, chunk}`, `:eof`, or `{:error, %Cordial.Error{}}`. If `file` has
  already been closed (for example, escaped from `with_file/4`), returns
  `{:error, %Cordial.Error{reason: :closed}}` without performing I/O.

  ## Options

    * `:timeout` — request timeout in milliseconds or `:infinity` (default `5_000`).
  """
  @spec read_chunk(File.t(), pos_integer(), keyword()) ::
          {:ok, binary()} | :eof | {:error, Error.t()}
  def read_chunk(file, max_bytes, opts \\ []) do
    deadline = Deadline.new(Options.fetch_timeout!(opts, @default_timeout))
    validate_file!(file)
    validate_chunk_size!(max_bytes)

    if File.closed?(file) do
      {:error, Error.new(:closed)}
    else
      {:ok, %{afc: afc, handle: handle}} = File.fetch(file)
      clamped = clamp_read_size(max_bytes, afc.max_frame_size)
      exchange(afc, {:file_read, handle, clamped}, deadline)
    end
  end

  @doc """
  Reads the entire contents of `path` into memory, bounded by `:max_bytes` and
  a single overall `:timeout` deadline.

  Requests `min(clamped_chunk_size, remaining_bytes + 1)` per chunk (with
  `:chunk_size` clamped to `max(max_frame_size - 40, 1)`) so oversized files
  fail fast after at most `max_bytes + 1` bytes with
  `{:error, %Cordial.Error{reason: :max_bytes_exceeded, detail: max_bytes}}`.
  Remote handle cleanup (`OP_FILE_CLOSE`) runs in `after` with a dedicated
  2-second timeout whenever `afc` is still open, leaving `afc` open unless
  `OP_FILE_CLOSE` itself times out or fails in flight.

  ## Options

    * `:max_bytes` — maximum bytes to read (`non_neg_integer()`, default 16 MiB).
    * `:chunk_size` — read chunk size in bytes (`1..0xFFFF_FFFF_FFFF_FFFF`,
      default 1 MiB, clamped to `max(max_frame_size - 40, 1)`).
    * `:timeout` — overall operation timeout in milliseconds or `:infinity`
      (default `5_000`).
  """
  @spec read_file(t(), String.t(), keyword()) :: {:ok, binary()} | {:error, Error.t()}
  def read_file(afc, path, opts \\ []) do
    opts = Options.validate!(opts, :afc_read_file)
    validate_client!(afc)
    validate_path!(path)

    deadline = Deadline.new(Keyword.get(opts, :timeout, @default_timeout))
    max_bytes = Keyword.get(opts, :max_bytes, @default_max_bytes)
    requested_chunk = Keyword.get(opts, :chunk_size, @default_chunk_size)
    chunk_size = clamp_read_size(requested_chunk, afc.max_frame_size)

    with {:ok, handle} <- exchange(afc, {:file_open_ro, path}, deadline) do
      file = File.new(afc, handle, :read)

      try do
        read_file_loop(afc, handle, max_bytes, chunk_size, deadline, 0, [])
      after
        close_file_handle(file)
      end
    end
  end

  # ---------------------------------------------------------------------------
  # Synchronous single-exchange driver for `Cordial.Machine.AFC`
  # ---------------------------------------------------------------------------

  defp read_file_loop(afc, handle, max_bytes, chunk_size, deadline, acc_size, chunks) do
    remaining_bytes = max_bytes - acc_size
    to_read = min(chunk_size, remaining_bytes + 1)

    case exchange(afc, {:file_read, handle, to_read}, deadline) do
      :eof ->
        {:ok, IO.iodata_to_binary(:lists.reverse(chunks))}

      {:ok, chunk} ->
        new_size = acc_size + byte_size(chunk)

        if new_size > max_bytes do
          {:error, Error.new(:max_bytes_exceeded, max_bytes)}
        else
          read_file_loop(afc, handle, max_bytes, chunk_size, deadline, new_size, [chunk | chunks])
        end

      {:error, _} = error ->
        error
    end
  end

  defp exchange(%__MODULE__{} = afc, request, deadline) do
    if closed?(afc) do
      {:error, Error.new(:closed)}
    else
      do_exchange(afc, request, deadline)
    end
  end

  defp do_exchange(%__MODULE__{} = afc, request, deadline) do
    with :ok <- probe(afc, deadline),
         :ok <- unexpired(deadline) do
      packet_num = :atomics.add_get(afc.state, @slot_packet_num, 1)
      {machine, actions} = Machine.step(Machine.new(), {:request, packet_num, request})
      run_actions(actions, machine, afc, deadline, nil)
    end
  catch
    kind, reason ->
      best_effort_close(afc, deadline)
      :erlang.raise(kind, reason, __STACKTRACE__)
  end

  defp run_actions([], _machine, _afc, _deadline, result), do: result

  defp run_actions([{:reply, result} | rest], machine, afc, deadline, _prev) do
    run_actions(rest, machine, afc, deadline, result)
  end

  defp run_actions([:close | rest], machine, afc, deadline, result) do
    best_effort_close(afc, deadline)
    run_actions(rest, machine, afc, deadline, result)
  end

  defp run_actions([{:send, %AFCFrame{} = frame} | _rest], machine, afc, deadline, _prev) do
    case encode_and_send(afc, frame, deadline) do
      {:unsent, err} ->
        {:error, err}

      event ->
        {next_machine, actions} = Machine.step(machine, event)
        run_actions(actions, next_machine, afc, deadline, nil)
    end
  end

  defp encode_and_send(afc, frame, deadline) do
    with {:ok, bytes} <-
           AFCFrame.encode_raw(
             frame.operation,
             frame.packet_num,
             frame.header_payload,
             frame.data_payload,
             afc.max_frame_size
           ),
         timeout when timeout != 0 <- Deadline.remaining(deadline) do
      case Channel.send(afc.channel, bytes, timeout) do
        :ok -> recv_afc_frame(afc, deadline)
        {:error, err} -> late(failure(err), deadline)
      end
    else
      {:error, %Error{} = err} -> {:unsent, err}
      0 -> {:unsent, Error.new(:timeout)}
    end
  end

  defp probe(afc, deadline) do
    case Channel.recv(afc.channel, 0, 0) do
      {:error, %Error{reason: :timeout}} ->
        :ok

      {:ok, _unsolicited} ->
        best_effort_close(afc, deadline)
        {:error, Error.new(:invalid_frame, :unexpected_unsolicited_data)}

      {:error, %Error{} = err} ->
        best_effort_close(afc, deadline)
        {:error, err}
    end
  end

  defp unexpired(deadline) do
    if Deadline.remaining(deadline) == 0, do: {:error, Error.new(:timeout)}, else: :ok
  end

  defp recv_afc_frame(afc, deadline) do
    header_size = AFCFrame.header_size()

    with {:ok, header_bytes} <- recv_exact(afc.channel, header_size, deadline),
         {:ok, header} <- AFCFrame.decode_header(header_bytes, afc.max_frame_size),
         {:ok, body_bytes} <- recv_body(afc.channel, header.entire_length - header_size, deadline),
         {:ok, frame} <- AFCFrame.decode_body(header, body_bytes) do
      late({:frame, frame}, deadline)
    else
      {:error, reason} -> late(failure(reason), deadline)
    end
  end

  defp recv_body(_channel, 0, _deadline), do: {:ok, <<>>}
  defp recv_body(channel, body_len, deadline), do: recv_exact(channel, body_len, deadline)

  defp recv_exact(channel, length, deadline) do
    case Deadline.remaining(deadline) do
      0 ->
        {:error, :timeout}

      timeout ->
        case Channel.recv(channel, length, timeout) do
          {:ok, bytes} when byte_size(bytes) == length ->
            {:ok, bytes}

          {:ok, _short} ->
            {:error, Error.new(:invalid_frame, :incomplete_frame)}

          {:error, _} = err ->
            err
        end
    end
  end

  defp late(event, deadline) do
    if Deadline.remaining(deadline) == 0, do: :timeout, else: event
  end

  defp failure(:timeout), do: :timeout
  defp failure(%Error{reason: :timeout}), do: :timeout
  defp failure(%Error{reason: :closed}), do: :closed
  defp failure(%Error{} = err), do: {:error, err}

  # ---------------------------------------------------------------------------
  # Cleanup & validation helpers
  # ---------------------------------------------------------------------------

  defp close_file_handle(file) do
    File.mark_closed(file)
    {:ok, %{afc: afc, handle: handle}} = File.fetch(file)

    unless closed?(afc) do
      _ = exchange(afc, {:file_close, handle}, Deadline.new(@close_handle_timeout))
    end

    :ok
  catch
    _kind, _reason -> :ok
  end

  defp clamp_read_size(size, max_frame_size) do
    min(size, max(max_frame_size - AFCFrame.header_size(), 1))
  end

  defp mark_closed(%__MODULE__{state: state}) do
    :atomics.put(state, @slot_closed, 1)
  end

  defp best_effort_close(afc, deadline) do
    mark_closed(afc)
    Channel.close(afc.channel, Deadline.remaining(deadline))
  catch
    _kind, _reason -> :ok
  end

  defp validate_client!(%__MODULE__{}), do: :ok
  defp validate_client!(_other), do: raise(ArgumentError, "expected a %Cordial.AFC{}")

  defp validate_file!(file) do
    case File.fetch(file) do
      {:ok, _} -> :ok
      :error -> raise ArgumentError, "expected a %Cordial.AFC.File{}"
    end
  end

  defp validate_path!(path) when is_binary(path) and byte_size(path) > 0 do
    if String.valid?(path) and not String.contains?(path, <<0>>) do
      :ok
    else
      raise ArgumentError, "invalid path"
    end
  end

  defp validate_path!(_other), do: raise(ArgumentError, "invalid path")

  defp validate_chunk_size!(size) when is_integer(size) and size > 0 and size <= @max_u64, do: :ok
  defp validate_chunk_size!(_other), do: raise(ArgumentError, "invalid max_bytes")
end

defimpl Inspect, for: Cordial.AFC do
  use Cordial.Boundary, classify_to: Cordial

  def inspect(afc, _opts) do
    status = if Cordial.AFC.closed?(afc), do: "closed", else: "open"
    "#Cordial.AFC<#{status}>"
  end
end
