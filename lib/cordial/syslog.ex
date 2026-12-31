defmodule Cordial.Syslog do
  @moduledoc """
  Client for iOS `com.apple.syslog_relay` supporting both blocking pull streams
  and supervised push delivery with `:gen_tcp`-style `:active` credit
  backpressure.

  ## Blocking Pull (`with_stream/3`, `stream/2`, `close/1`)

  `with_stream/2,3` is the preferred scoped helper: it opens the stream with
  `stream/2`, runs your callback in the calling process, and always calls
  `close/1` in an `after` block so unused streams (including
  `Enum.take(stream, 0)`) and callback failures never leak a worker or socket.
  Consume the stream inside the callback; returning it or enumerating it
  after `with_stream/2,3` returns hits the closed worker and yields no entries.

  `stream/2` starts the same `Cordial.Server.Syslog` worker as `open/3`, in
  passive (`active: false`) mode under `:cordial`'s internal supervision tree,
  and returns a lazy `%Cordial.Syslog.Stream{}` (`Enumerable`) that pulls
  entries from it with `active` credit. The worker monitors the calling process
  and is stopped automatically when the stream reaches EOF, halts early, raises
  an error, or when the calling process exits. Call `close/1` (for example in
  an `after` block) if the returned stream may be discarded without ever
  starting enumeration (such as `Enum.take(stream, 0)`).

  ## Supervised Push (`open/3`, `setopts/3`, `stop/2`)

  `open/3` opens `com.apple.syslog_relay` and attaches the passive channel to a
  `restart: :temporary`, unlinked `Cordial.Server.Syslog` worker under
  `:cordial`'s internal supervision tree. Opening a worker when the `:cordial`
  application is not started closes the opened channel and exits with
  `:noproc`. Stopping the `:cordial` application terminates running syslog
  workers, closes their device sockets, and notifies active push consumers with
  `{tag, :closed}` (pull streams end cleanly).

  The worker monitors the `:into` consumer process (defaulting to `self()`) and
  delivers:

    * `{tag, {:syslog, entry}}` — a NUL-delimited syslog entry (`binary()`).
    * `{tag, :passive}` — emitted when integer `active: n` credit reaches `0`.
    * `{tag, :closed}` — the device or `usbmuxd` closed the syslog stream.
    * `{tag, {:error, %Cordial.Error{}}}` — a transport or framing error (when
      valid entries precede a framing error beyond remaining credit, the error
      is deferred until those buffered entries are drained via `setopts/3`).

  If the `:into` consumer exits, the worker closes the device socket and stops
  cleanly without affecting other processes. While `open/3` is still setting up
  the channel, the worker also monitors the opening process so a crashed opener
  does not leak an unattached worker; once `open/3` returns, the worker's
  lifetime follows `:into`.

  The internal supervisor layout is not part of the public API; rely on
  consumer lifetime, `stop/2`, and `close/1` rather than supervisor names.

  ## Sessions

  Given a `Cordial.Session`, `with_stream/3`, `stream/2`, and `open/3` issue
  one `StartService` request on it in the calling process. Call them from the
  process using the session, and not while another request on it is in flight.
  The worker receives only the service channel, so the session can be closed as
  soon as `stream/2` or `open/3` returns (or inside a `with_stream/3` callback).
  """

  alias Cordial.{Channel, Deadline, Error, Options, Worker}
  alias Cordial.Server.Syslog, as: ServerSyslog
  alias Cordial.Syslog.Stream, as: SyslogStream

  @service_name "com.apple.syslog_relay"
  @default_timeout 5_000
  @cleanup_timeout 1_000
  @default_max_frame_size 1024 * 1024

  @type active_mode :: true | false | :once | non_neg_integer()

  # ---------------------------------------------------------------------------
  # Blocking Pull (Enumerable)
  # ---------------------------------------------------------------------------

  @doc """
  Opens a syslog pull stream with `stream/2`, runs `fun.(stream)` in the
  calling process, and closes the stream in an `after` block when the callback
  finishes.

  Returns the callback result unchanged. Raises, throws, and exits propagate
  unchanged after cleanup (including `%Cordial.Error{}` raised during
  enumeration). If setup fails, the callback is skipped and the
  `{:error, %Cordial.Error{}}` tuple from `stream/2` is returned unchanged. If
  the `:cordial` application is not running, the opened channel is closed and
  the call exits with `:noproc`.

  Consume the stream inside `fun`. Returning the stream or enumerating it after
  `with_stream/2,3` returns hits the closed worker and yields no entries. Only
  the calling process may enumerate the stream (any other raises
  `ArgumentError`). Credit-based delivery and bounded worker cleanup match
  `stream/2` and `close/1`.

  Accepts the same options as `stream/2`. `:timeout` covers setup only;
  `:recv_timeout` bounds each entry wait while enumerating inside `fun`. A
  borrowed `Cordial.Session` stays open. Use `stream/2` and `close/1` directly
  to hold a stream beyond a callback.

      Cordial.Syslog.with_stream(device, [recv_timeout: 5_000], fn stream ->
        stream
        |> Stream.filter(&String.contains?(&1, "MyApp"))
        |> Enum.take(100)
      end)
  """
  @spec with_stream(Cordial.target(), (SyslogStream.t() -> result)) ::
          result | {:error, Error.t()}
        when result: term()
  @spec with_stream(Cordial.target(), keyword(), (SyslogStream.t() -> result)) ::
          result | {:error, Error.t()}
        when result: term()
  def with_stream(target, opts \\ [], fun) when is_function(fun, 1) do
    with {:ok, stream} <- stream(target, opts) do
      try do
        fun.(stream)
      after
        close(stream)
      end
    end
  end

  @doc """
  Opens `com.apple.syslog_relay` on `target` (`%Cordial.Device{}`, UDID, or a
  `Cordial.Session`) and returns a lazy
  `%Cordial.Syslog.Stream{}` (`Enumerable`) yielding NUL-delimited syslog
  entries (`binary()`).

  The stream is backed by an unlinked `restart: :temporary`
  `Cordial.Server.Syslog` worker, started passive (`active: false`) under
  `:cordial`'s internal supervision tree and monitoring the caller. If the
  `:cordial` application is not running, the opened channel is closed and the
  call exits with `:noproc`. The worker is stopped automatically when the
  stream reaches EOF, halts early (for example via `Enum.take/2`), encounters
  a transport, timeout, or framing error (which raises `%Cordial.Error{}`),
  when `:cordial` stops, or when the calling process exits.

  Entries are delivered to the calling process, so only the caller can
  enumerate the stream; enumerating it from another process raises
  `ArgumentError`.

  Because the service is opened and the worker started eagerly so connection
  and `StartService` errors surface immediately, call `close/1` (for example
  in an `after` block) if the stream may be discarded without ever starting
  enumeration — including `Enum.take(stream, 0)` (which returns `[]`) and
  `Stream.take(stream, 0)` (which returns an empty stream), neither of which
  invokes `Enumerable.reduce/3` on `stream`.

  ## Options

    * `:endpoint` — defaults to the device or session endpoint, otherwise
      `{:local, "/var/run/usbmuxd"}`. Conflicting endpoint or transport options raise.
    * `:pair_record` — optional pair record map or `%Cordial.Transport.PairRecord{}`.
    * `:timeout` — setup timeout in milliseconds or `:infinity` (default
      `5_000`).
    * `:recv_timeout` — how long to wait for each entry while consuming the
      stream, in milliseconds or `:infinity` (default `:infinity`). `0` polls
      already-delivered events without blocking or requesting new credit (so a
      fresh pull stream raises `%Cordial.Error{reason: :timeout}` immediately
      while still stopping its worker cleanly).
    * `:max_frame_size` — maximum NUL-delimited entry size in bytes (default
      `1_048_576`).
    * `:transport` — optional `Cordial.Transport` module.
  """
  @spec stream(Cordial.target(), keyword()) :: {:ok, SyslogStream.t()} | {:error, Error.t()}
  def stream(target, opts \\ [])

  def stream(target, opts) do
    cfg = parse_stream_opts!(opts)
    tag = make_ref()

    with {:ok, pid} <- open_worker(target, tag, cfg) do
      {:ok, SyslogStream.new(pid, tag, cfg.recv_timeout)}
    end
  end

  @doc """
  Stops the worker behind a pull stream returned by `stream/2`, closing the
  device socket.

  Use this to release the device socket when a stream is discarded without
  starting enumeration (for example, after `Enum.take(stream, 0)` or
  `Stream.take(stream, 0)`, neither of which invokes `Enumerable.reduce/3` on
  `stream`). Safe to call in an `after` block even when the stream was already
  enumerated — closing is idempotent.
  """
  @spec close(SyslogStream.t()) :: :ok
  def close(%SyslogStream{} = stream) do
    SyslogStream.close(stream)
  end

  # ---------------------------------------------------------------------------
  # Non-Blocking Push with :active Backpressure
  # ---------------------------------------------------------------------------

  @doc """
  Opens `com.apple.syslog_relay` on `target` (`%Cordial.Device{}`, UDID, or a
  `Cordial.Session`) and starts an unlinked `restart: :temporary`
  `Cordial.Server.Syslog` worker under `:cordial`'s internal supervision tree.
  If the `:cordial` application is not running, the opened channel is closed
  and the call exits with `:noproc`. Stopping `:cordial` terminates the worker,
  closes the device socket, and delivers `{tag, :closed}` to `:into`.

  Pass `:into` when opening a stream from a short-lived process on behalf of a
  longer-lived consumer: once `open/3` returns, the worker monitors `:into`
  rather than the opener.

  ## Options

    * `:into` — recipient PID for syslog messages, monitored via
      `Process.monitor/1` (default `self()`).
    * `:active` — initial flow-control mode: `true | false | :once | non_neg_integer()`
      (default `:once`).
    * `:max_frame_size` — maximum NUL-delimited entry size in bytes (default
      `1_048_576`).
    * `:name` — optional `GenServer` registration name for the worker.
    * `:endpoint` — defaults to the device or session endpoint, otherwise
      `{:local, "/var/run/usbmuxd"}`. Conflicting endpoint or transport options raise.
    * `:pair_record` — optional pair record map or `%Cordial.Transport.PairRecord{}`.
    * `:timeout` — setup timeout in milliseconds or `:infinity` (default `5_000`).
    * `:transport` — optional `Cordial.Transport` module.
  """
  @spec open(Cordial.target(), term(), keyword()) :: {:ok, pid()} | {:error, Error.t()}
  def open(target, tag, opts \\ [])

  def open(target, tag, opts) do
    open_worker(target, tag, parse_open_opts!(opts))
  end

  defp open_worker(target, tag, cfg) do
    deadline = Deadline.new(cfg.timeout)

    service_opts =
      cfg.service_opts
      |> Options.service_opts()
      |> Keyword.put(:timeout, Deadline.remaining(deadline))

    with {:ok, %Channel{} = channel} <-
           Cordial.open_service(target, @service_name, service_opts) do
      attach_to_worker(channel, tag, cfg, deadline)
    end
  end

  @doc """
  Updates flow-control options on a running `Cordial.Syslog` worker
  (`active: true | false | :once | non_neg_integer()`).

  Positive integer updates (`active: n` with `n > 0`) add `n` to any remaining
  integer credit, or set credit to `n` when transitioning from `false`, `true`,
  or `:once` (matching `:inet.setopts/2`). Setting `active: 0` immediately
  transitions to passive (`false`) and delivers `{tag, :passive}`, while
  `active: false`, `active: true`, and `active: :once` replace the current mode.
  When the worker is draining buffered valid entries ahead of a deferred
  framing error, a credit grant that empties the queue delivers those entries
  followed by `{tag, {:error, %Cordial.Error{}}}`, returns `:ok`, and stops the
  worker cleanly. Negative integers and any other option raise `ArgumentError`.
  """
  @spec setopts(GenServer.server(), keyword(), timeout()) :: :ok | {:error, Error.t()}
  def setopts(syslog, opts, timeout \\ @default_timeout)

  def setopts(syslog, opts, timeout) do
    opts = Options.validate!(opts, :setopts)

    valid_timeout = Options.timeout!(timeout)
    Worker.call(fn -> ServerSyslog.setopts(syslog, opts, valid_timeout) end)
  end

  @doc """
  Stops the `Cordial.Syslog` worker cleanly, closing the underlying device
  socket if still open and notifying the consumer with `{tag, :closed}` when no
  terminal event has been delivered yet (including while draining buffered
  entries ahead of a deferred framing error, discarding the undelivered entries
  and pending error).

  Idempotent if the worker has already stopped.
  """
  @spec stop(GenServer.server(), timeout()) :: :ok
  def stop(syslog, timeout \\ @default_timeout) do
    valid_timeout = Options.timeout!(timeout)
    Worker.stop(syslog, fn -> ServerSyslog.stop(syslog, valid_timeout) end)
  end

  # ---------------------------------------------------------------------------
  # Supervised push worker helpers
  # ---------------------------------------------------------------------------

  defp attach_to_worker(
         %Channel{transport: transport, socket: socket} = channel,
         tag,
         cfg,
         deadline
       ) do
    worker_opts =
      [
        transport: transport,
        into: cfg.into,
        opener: self(),
        tag: tag,
        active: cfg.active
      ]
      |> maybe_put_opt(:max_frame_size, cfg.max_frame_size)
      |> maybe_put_opt(:name, cfg.name)

    with {:ok, pid} <- start_worker_or_close(channel, worker_opts, deadline) do
      case transfer_and_attach(channel, pid, socket, deadline) do
        :ok ->
          {:ok, pid}

        {:error, %Error{reason: :timeout} = err} ->
          :ok = Channel.close(channel, Deadline.remaining(deadline))
          :ok = Worker.kill(pid)
          {:error, err}

        {:error, err} ->
          :ok = Channel.close(channel, Deadline.remaining(deadline))
          :ok = stop_or_kill_worker(pid)
          {:error, err}
      end
    end
  end

  defp start_worker_or_close(channel, worker_opts, deadline) do
    case start_worker_within_deadline(worker_opts, deadline) do
      {:ok, pid} ->
        {:ok, pid}

      {:error, err} ->
        :ok = Channel.close(channel, Deadline.remaining(deadline))
        {:error, err}
    end
  catch
    kind, reason ->
      :ok = Channel.close(channel, Deadline.remaining(deadline))
      :erlang.raise(kind, reason, __STACKTRACE__)
  end

  defp start_worker_within_deadline(worker_opts, deadline) do
    case Deadline.remaining(deadline) do
      0 ->
        {:error, Error.new(:timeout)}

      _timeout ->
        Worker.start_child(Cordial.Syslog.Supervisor, {ServerSyslog, worker_opts})
    end
  end

  defp transfer_and_attach(channel, pid, socket, deadline) do
    with :ok <- Channel.controlling_process(channel, pid) do
      Worker.call(fn -> ServerSyslog.attach(pid, socket, Deadline.remaining(deadline)) end)
    end
  end

  defp stop_or_kill_worker(pid) do
    Worker.stop_or_kill(pid, fn -> ServerSyslog.stop(pid, @cleanup_timeout) end)
  end

  # ---------------------------------------------------------------------------
  # Option parsing & call safety helpers
  # ---------------------------------------------------------------------------

  defp parse_stream_opts!(opts) do
    opts = Options.validate!(opts, :stream)
    max_frame_size = Keyword.get(opts, :max_frame_size, @default_max_frame_size)

    %{
      into: self(),
      active: false,
      max_frame_size: max_frame_size,
      name: nil,
      timeout: Keyword.get(opts, :timeout, @default_timeout),
      recv_timeout: Keyword.get(opts, :recv_timeout, :infinity),
      service_opts: opts
    }
  end

  defp parse_open_opts!(opts) do
    opts = Options.validate!(opts, :push)
    into = Keyword.get(opts, :into, self())
    active = Keyword.get(opts, :active, :once)
    max_frame_size = Keyword.get(opts, :max_frame_size)
    name = Keyword.get(opts, :name)

    %{
      into: into,
      active: active,
      max_frame_size: max_frame_size,
      name: name,
      timeout: Keyword.get(opts, :timeout, @default_timeout),
      service_opts: opts
    }
  end

  defp maybe_put_opt(opts, _key, nil), do: opts
  defp maybe_put_opt(opts, key, val), do: Keyword.put(opts, key, val)
end
