defmodule Cordial.Syslog do
  @moduledoc """
  Client for iOS `com.apple.syslog_relay` supporting both blocking pull streams
  and supervised push delivery with `:gen_tcp`-style `:active` credit
  backpressure.

  ## Blocking Pull (`stream/2`, `close/1`)

  `stream/2` opens `com.apple.syslog_relay` in passive mode via
  `Cordial.open_service/3` and returns a lazy `%Cordial.Syslog.Stream{}`
  (`Enumerable`) backed by `Stream.resource/3` and `Cordial.Wire.Buffer`
  (`:null` framing). No extra worker process is started, and the underlying
  channel is closed automatically when the stream reaches EOF, halts early, or
  raises an error. Call `close/1` (for example in an `after` block) if the
  returned stream may be discarded without ever starting enumeration (such as
  `Enum.take(stream, 0)`).

  ## Supervised Push (`open/3`, `setopts/3`, `stop/2`)

  `open/3` opens `com.apple.syslog_relay` and attaches the passive channel to a
  `restart: :temporary`, unlinked `Cordial.Server.Syslog` worker under
  `Cordial.WorkerSupervisor` (or a custom `:supervisor`).

  The worker monitors the `:into` consumer process (defaulting to `self()`) and
  delivers:

    * `{tag, {:syslog, entry}}` — a NUL-delimited syslog entry (`binary()`).
    * `{tag, :passive}` — emitted when integer `active: n` credit reaches `0`.
    * `{tag, :closed}` — the device or `usbmuxd` closed the syslog stream.
    * `{tag, {:error, %Cordial.Error{}}}` — a transport or framing error.

  If the `:into` consumer exits, the worker closes the device socket and stops
  cleanly without affecting other processes.
  """

  alias Cordial.{Channel, Deadline, Error, Worker}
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
  Opens `com.apple.syslog_relay` on `target` (`%Cordial.Device{}`, UDID, or an
  active `Cordial.Lockdown` session) in passive mode and returns a lazy
  `%Cordial.Syslog.Stream{}` (`Enumerable`) yielding NUL-delimited syslog
  entries (`binary()`).

  No extra worker process is started. The underlying channel is closed
  automatically when the stream reaches EOF, halts early (for example via
  `Enum.take/2`), or encounters a transport, timeout, or framing error (which
  raises `%Cordial.Error{}`).

  Because the service channel is opened eagerly so connection and
  `StartService` errors surface immediately, call `close/1` (for example in an
  `after` block) if the stream may be discarded without ever starting
  enumeration — including `Enum.take(stream, 0)` (which returns `[]`) and
  `Stream.take(stream, 0)` (which returns an empty stream), neither of which
  invokes `Enumerable.reduce/3` on `stream`.

  ## Options

    * `:endpoint` — `usbmuxd` endpoint (default `{:local, "/var/run/usbmuxd"}`).
    * `:pair_record` — optional pair record map or `%Cordial.Transport.PairRecord{}`.
    * `:supervisor` — optional `DynamicSupervisor` for ephemeral `Lockdown` setup.
    * `:timeout` — timeout for opening `com.apple.syslog_relay` in milliseconds
      or `:infinity` (default `5_000`).
    * `:recv_timeout` — per-read timeout while consuming the stream in
      milliseconds or `:infinity` (default `:infinity`).
    * `:max_frame_size` — maximum NUL-delimited entry size in bytes (default
      `1_048_576`).
    * `:transport` — optional `Cordial.Transport` module.
  """
  @spec stream(Cordial.target(), keyword()) :: {:ok, SyslogStream.t()} | {:error, Error.t()}
  def stream(target, opts \\ [])

  def stream(target, opts) when is_list(opts) do
    with {:ok, cfg} <- parse_stream_opts(opts),
         {:ok, %Channel{} = channel} <-
           Cordial.open_service(target, @service_name, cfg.service_opts) do
      {:ok, SyslogStream.new(channel, cfg.max_frame_size, cfg.recv_timeout)}
    end
  end

  def stream(_target, opts) do
    {:error, Error.new(:invalid_option, opts)}
  end

  @doc """
  Closes the underlying channel for a pull stream returned by `stream/2`.

  Use this to release the device socket when a stream is discarded without
  starting enumeration (for example, after `Enum.take(stream, 0)` or
  `Stream.take(stream, 0)`, neither of which invokes `Enumerable.reduce/3` on
  `stream`). Safe to call in an `after` block even when the stream was already
  enumerated — the underlying channel is closed at most once.
  """
  @spec close(SyslogStream.t()) :: :ok
  def close(%SyslogStream{} = stream) do
    SyslogStream.close(stream)
  end

  # ---------------------------------------------------------------------------
  # Non-Blocking Push with :active Backpressure
  # ---------------------------------------------------------------------------

  @doc """
  Opens `com.apple.syslog_relay` on `target` (`%Cordial.Device{}`, UDID, or an
  active `Cordial.Lockdown` session) and starts an unlinked `restart: :temporary`
  `Cordial.Server.Syslog` worker under `Cordial.WorkerSupervisor` (or the
  `DynamicSupervisor` specified via `:supervisor`).

  ## Options

    * `:into` — recipient PID for syslog messages, monitored via
      `Process.monitor/1` (default `self()`).
    * `:active` — initial flow-control mode: `true | false | :once | non_neg_integer()`
      (default `:once`).
    * `:supervisor` — `DynamicSupervisor` name or PID (default
      `Cordial.WorkerSupervisor`).
    * `:max_frame_size` — maximum NUL-delimited entry size in bytes (default
      `1_048_576`).
    * `:name` — optional `GenServer` registration name for the worker.
    * `:endpoint` — `usbmuxd` endpoint (default `{:local, "/var/run/usbmuxd"}`).
    * `:pair_record` — optional pair record map or `%Cordial.Transport.PairRecord{}`.
    * `:timeout` — setup timeout in milliseconds or `:infinity` (default `5_000`).
    * `:transport` — optional `Cordial.Transport` module.
  """
  @spec open(Cordial.target(), term(), keyword()) :: {:ok, pid()} | {:error, Error.t()}
  def open(target, tag, opts \\ [])

  def open(target, tag, opts) when is_list(opts) do
    with {:ok, cfg} <- parse_open_opts(opts),
         deadline = Deadline.new(cfg.timeout),
         service_opts =
           Keyword.put(cfg.service_opts, :timeout, Deadline.remaining(deadline)),
         {:ok, %Channel{} = channel} <-
           Cordial.open_service(target, @service_name, service_opts) do
      attach_to_worker(channel, tag, cfg, deadline)
    end
  end

  def open(_target, _tag, opts) do
    {:error, Error.new(:invalid_option, opts)}
  end

  @doc """
  Updates flow-control options on a running `Cordial.Syslog` worker
  (`active: true | false | :once | non_neg_integer()`).

  Positive integer updates (`active: n` with `n > 0`) add `n` to any remaining
  integer credit, or set credit to `n` when transitioning from `false`, `true`,
  or `:once` (matching `:inet.setopts/2`). Setting `active: 0` immediately
  transitions to passive (`false`) and delivers `{tag, :passive}`, while
  `active: false`, `active: true`, and `active: :once` replace the current mode.
  Negative integers are rejected with `:invalid_option`.
  """
  @spec setopts(GenServer.server(), keyword(), timeout()) :: :ok | {:error, Error.t()}
  def setopts(syslog, opts, timeout \\ @default_timeout)

  def setopts(syslog, opts, timeout) when is_list(opts) do
    with {:ok, valid_timeout} <- Deadline.validate_timeout(timeout) do
      Worker.call(fn -> ServerSyslog.setopts(syslog, opts, valid_timeout) end)
    end
  end

  def setopts(_syslog, opts, _timeout) do
    {:error, Error.new(:invalid_option, opts)}
  end

  @doc """
  Stops the `Cordial.Syslog` worker cleanly, closing the underlying device
  socket and notifying the consumer with `{tag, :closed}` if still open.

  Idempotent if the worker has already stopped.
  """
  @spec stop(GenServer.server(), timeout()) :: :ok
  def stop(syslog, timeout \\ @default_timeout) do
    valid_timeout =
      case Deadline.validate_timeout(timeout) do
        {:ok, t} -> t
        {:error, _} -> @default_timeout
      end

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

    with {:ok, pid} <- start_worker_or_close(channel, cfg.supervisor, worker_opts, deadline) do
      case transfer_and_attach(channel, pid, socket, deadline) do
        :ok ->
          {:ok, pid}

        {:error, %Error{reason: :timeout} = err} ->
          :ok = Channel.close(channel)
          :ok = Worker.kill(pid)
          {:error, err}

        {:error, err} ->
          :ok = Channel.close(channel)
          :ok = stop_or_kill_worker(pid, @cleanup_timeout)
          {:error, err}
      end
    end
  end

  defp start_worker_or_close(channel, supervisor, worker_opts, deadline) do
    case start_worker_within_deadline(supervisor, worker_opts, deadline) do
      {:ok, pid} ->
        {:ok, pid}

      {:error, err} ->
        :ok = Channel.close(channel)
        {:error, err}
    end
  catch
    kind, reason ->
      :ok = Channel.close(channel)
      :erlang.raise(kind, reason, __STACKTRACE__)
  end

  defp start_worker_within_deadline(supervisor, worker_opts, deadline) do
    case Deadline.remaining(deadline) do
      0 ->
        {:error, Error.new(:timeout)}

      _timeout ->
        start_worker(supervisor, worker_opts)
    end
  end

  defp transfer_and_attach(channel, pid, socket, deadline) do
    with :ok <- Channel.controlling_process(channel, pid) do
      Worker.call(fn -> ServerSyslog.attach(pid, socket, Deadline.remaining(deadline)) end)
    end
  end

  defp start_worker(supervisor, worker_opts) do
    Worker.start_child(supervisor, {ServerSyslog, worker_opts})
  end

  defp stop_or_kill_worker(pid, timeout) when is_pid(pid) do
    Worker.stop(pid, fn -> ServerSyslog.stop(pid, timeout) end)
  catch
    :exit, {:timeout, _} -> Worker.kill(pid)
  end

  # ---------------------------------------------------------------------------
  # Option parsing & call safety helpers
  # ---------------------------------------------------------------------------

  defp parse_stream_opts(opts) do
    if Keyword.keyword?(opts) do
      max_frame_size = Keyword.get(opts, :max_frame_size, @default_max_frame_size)
      recv_timeout = Keyword.get(opts, :recv_timeout, :infinity)
      timeout = Keyword.get(opts, :timeout, @default_timeout)

      with :ok <- validate_max_frame_size(max_frame_size),
           {:ok, valid_recv_timeout} <- Deadline.validate_timeout(recv_timeout, :recv_timeout),
           {:ok, _valid_timeout} <- Deadline.validate_timeout(timeout) do
        {:ok,
         %{
           max_frame_size: max_frame_size,
           recv_timeout: valid_recv_timeout,
           service_opts: Keyword.drop(opts, [:max_frame_size, :recv_timeout])
         }}
      end
    else
      {:error, Error.new(:invalid_option, opts)}
    end
  end

  defp parse_open_opts(opts) do
    if Keyword.keyword?(opts) do
      validate_open_opts(opts)
    else
      {:error, Error.new(:invalid_option, opts)}
    end
  end

  defp validate_open_opts(opts) do
    into = Keyword.get(opts, :into, self())
    active = Keyword.get(opts, :active, :once)
    supervisor = Keyword.get(opts, :supervisor, Cordial.WorkerSupervisor)
    max_frame_size = Keyword.get(opts, :max_frame_size)
    name = Keyword.get(opts, :name)
    timeout = Keyword.get(opts, :timeout, @default_timeout)

    with :ok <- validate_into(into),
         :ok <- validate_active(active),
         :ok <- validate_supervisor(supervisor),
         :ok <- validate_optional_name(name),
         :ok <- validate_optional_max_frame_size(max_frame_size),
         {:ok, valid_timeout} <- Deadline.validate_timeout(timeout) do
      {:ok,
       %{
         into: into,
         active: active,
         supervisor: supervisor,
         max_frame_size: max_frame_size,
         name: name,
         timeout: valid_timeout,
         service_opts: Keyword.drop(opts, [:into, :active, :max_frame_size, :name])
       }}
    end
  end

  defp validate_into(into) when is_pid(into), do: :ok
  defp validate_into(into), do: {:error, Error.new(:invalid_option, {:into, into})}

  defp validate_active(active) do
    if valid_active?(active),
      do: :ok,
      else: {:error, Error.new(:invalid_option, {:active, active})}
  end

  defp validate_supervisor(supervisor) do
    if valid_server?(supervisor),
      do: :ok,
      else: {:error, Error.new(:invalid_option, {:supervisor, supervisor})}
  end

  defp validate_optional_name(nil), do: :ok

  defp validate_optional_name(name) do
    if valid_name?(name), do: :ok, else: {:error, Error.new(:invalid_option, {:name, name})}
  end

  defp validate_optional_max_frame_size(nil), do: :ok
  defp validate_optional_max_frame_size(size), do: validate_max_frame_size(size)

  defp validate_max_frame_size(size) when is_integer(size) and size >= 0, do: :ok

  defp validate_max_frame_size(size),
    do: {:error, Error.new(:invalid_option, {:max_frame_size, size})}

  defp valid_active?(true), do: true
  defp valid_active?(false), do: true
  defp valid_active?(:once), do: true
  defp valid_active?(n) when is_integer(n) and n >= 0, do: true
  defp valid_active?(_other), do: false

  defp valid_server?(pid) when is_pid(pid), do: true

  defp valid_server?(name)
       when is_atom(name) and not is_nil(name) and not is_boolean(name),
       do: true

  defp valid_server?({:global, _term}), do: true

  defp valid_server?({:via, mod, _term})
       when is_atom(mod) and not is_nil(mod) and not is_boolean(mod),
       do: true

  defp valid_server?({name, target_node})
       when is_atom(name) and not is_nil(name) and not is_boolean(name) and
              is_atom(target_node) and not is_nil(target_node) and not is_boolean(target_node),
       do: true

  defp valid_server?(_other), do: false

  defp valid_name?(name)
       when is_atom(name) and not is_nil(name) and not is_boolean(name),
       do: true

  defp valid_name?({:global, _term}), do: true

  defp valid_name?({:via, mod, _term})
       when is_atom(mod) and not is_nil(mod) and not is_boolean(mod),
       do: true

  defp valid_name?(_other), do: false

  defp maybe_put_opt(opts, _key, nil), do: opts
  defp maybe_put_opt(opts, key, val), do: Keyword.put(opts, key, val)
end
