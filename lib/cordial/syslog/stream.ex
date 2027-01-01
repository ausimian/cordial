defmodule Cordial.Syslog.Stream do
  @moduledoc """
  Lazy `Enumerable` handle returned by `Cordial.Syslog.stream/2`.

  The handle wraps the `Cordial.Server.Syslog` worker that `stream/2` starts
  with `active: false` and a private tag. Enumerating it grants the worker
  delivery credit in small batches (unless `recv_timeout: 0`, which polls
  already-delivered events without requesting new credit) and yields each
  NUL-delimited syslog entry as it arrives. The worker is stopped when
  enumeration reaches EOF, halts early (including immediate `{:halt, acc}`
  reductions such as `Enum.zip([], stream)`), or raises an error.

  The worker delivers entries to the process that called
  `Cordial.Syslog.stream/2`, so only that process can enumerate the stream;
  enumerating it from any other process raises `ArgumentError`.

  Because `Cordial.Syslog.stream/2` opens `com.apple.syslog_relay` eagerly so
  connection and `StartService` errors surface up front, call
  `Cordial.Syslog.close/1` (for example in an `after` block) whenever a stream
  may be discarded without starting enumeration — including
  `Enum.take(stream, 0)` (which returns `[]`) and `Stream.take(stream, 0)`
  (which returns an empty stream), neither of which invokes
  `Enumerable.reduce/3` on the stream.
  """

  alias Cordial.{Deadline, Error, Transport, Worker}
  alias Cordial.Server.Syslog, as: ServerSyslog

  # Entries granted per `setopts/3` round trip. Bounds how many entries can sit
  # in the owner's mailbox ahead of the consumer.
  @credit 32
  @call_timeout 5_000
  # Graceful stop budget before killing a stalled worker. Derived from
  # `Transport.default_close_timeout/0` (50 ms) with headroom so a healthy
  # worker finishes `transport.close/1` and `terminate/2` (including TLS close)
  # without waiting `@call_timeout` when stuck rearming or closing the socket.
  @stop_timeout Transport.default_close_timeout() * 5

  @type t :: %__MODULE__{
          worker: pid(),
          tag: reference(),
          owner: pid(),
          recv_timeout: timeout()
        }

  @enforce_keys [:worker, :tag, :owner, :recv_timeout]
  defstruct [:worker, :tag, :owner, :recv_timeout]

  @doc false
  @spec new(pid(), reference(), timeout()) :: t()
  def new(worker, tag, recv_timeout) when is_pid(worker) and is_reference(tag) do
    %__MODULE__{worker: worker, tag: tag, owner: self(), recv_timeout: recv_timeout}
  end

  @doc """
  Stops the worker behind `stream`, closing the device socket.

  When called by the owner process, demonitors and flushes any active
  enumeration monitors for `stream` (such as from an abandoned suspended
  reduction). Requests a graceful stop within a short bounded timeout (covering
  a healthy worker's `terminate/2`, including TLS shutdown) and brutally kills
  the worker if it is stalled, then flushes any remaining stream messages from
  the owner's mailbox when called by the owner.

  Idempotent: safe to call multiple times or after enumeration has already
  completed.
  """
  @spec close(t()) :: :ok
  def close(%__MODULE__{worker: worker, tag: tag, owner: owner}) do
    if self() == owner, do: demonitor_tracked(tag)

    :ok = Worker.stop_or_kill(worker, fn -> ServerSyslog.stop(worker, @stop_timeout) end)

    # A worker that stops while the stream is open sends `{tag, :closed}`, and
    # an early halt can leave undelivered entries behind.
    if self() == owner, do: flush(tag)

    :ok
  end

  @doc false
  def reduce(%__MODULE__{owner: owner} = stream, acc, fun) do
    ensure_owner!(owner)

    stream
    |> to_resource()
    |> Enumerable.reduce(acc, fun)
  end

  defp to_resource(%__MODULE__{worker: worker, tag: tag, owner: owner} = stream) do
    Stream.resource(
      fn ->
        mon = Process.monitor(worker)
        track_monitor(tag, mon)
        {:pull, mon}
      end,
      &next(stream, &1),
      fn {_phase, mon} ->
        if self() == owner do
          untrack_monitor(tag, mon)
          Process.demonitor(mon, [:flush])
          close(stream)
        end
      end
    )
  end

  defp ensure_owner!(owner) do
    if self() != owner do
      raise ArgumentError,
            "a Cordial.Syslog stream can only be enumerated by the process " <>
              "that called Cordial.Syslog.stream/2"
    end
  end

  # `:pull` grants a fresh batch of credit; `:recv` waits on credit already
  # granted. The worker answers `{tag, :passive}` once the batch is spent.
  # `recv_timeout` bounds the credit grant and the wait for the entry together.
  # With a zero budget (for example `recv_timeout: 0`), skip the credit-grant
  # call and poll already-delivered mailbox events directly so a healthy worker
  # is never sent a 0 ms `GenServer.call`.
  #
  # If `close/1` already demonitored `mon` (for instance, a suspended
  # continuation resumed after `close/1` or `with_stream/3`), halt immediately
  # instead of waiting on a monitor that will never emit `:DOWN`.
  defp next(%__MODULE__{tag: tag, owner: owner} = stream, {phase, mon}) do
    ensure_owner!(owner)

    if monitor_tracked?(tag, mon) do
      do_next(stream, phase, mon)
    else
      {:halt, {phase, mon}}
    end
  end

  defp do_next(%__MODULE__{worker: worker, recv_timeout: recv_timeout} = stream, :pull, mon) do
    deadline = Deadline.new(recv_timeout)

    case Deadline.remaining(deadline) do
      0 ->
        receive_entry(stream, mon, 0)

      timeout ->
        case grant_credit(worker, timeout) do
          # Leave worker shutdown to `close/1` (`Stream.resource`'s `after`
          # callback): a short `recv_timeout` can time out a healthy worker
          # under scheduler lag, so `close/1` tries a bounded graceful stop
          # (`@stop_timeout`) before killing a genuinely stalled worker.
          {:call_timeout, err} ->
            raise err

          # `:ok`, a worker reply (including `%Error{reason: :timeout}`), or a
          # worker exit: a failed grant still sends any entries it drained and the
          # terminal event before the reply, so they are read in order.
          _result ->
            receive_entry(stream, mon, Deadline.remaining(deadline))
        end
    end
  end

  defp do_next(%__MODULE__{recv_timeout: recv_timeout} = stream, :recv, mon) do
    receive_entry(stream, mon, recv_timeout)
  end

  defp grant_credit(worker, timeout) do
    # Call `GenServer.call/3` directly rather than `ServerSyslog.setopts/3`
    # because `setopts/3` folds call-timeout exits into
    # `{:error, %Error{reason: :timeout}}`, which would be indistinguishable
    # from a timeout error returned by the worker after draining entries.
    GenServer.call(worker, {:setopts, [active: @credit]}, timeout)
  catch
    :exit, {:timeout, _} -> {:call_timeout, Error.new(:timeout)}
    # The worker died mid-call; its `:DOWN` carries the reason.
    :exit, _reason -> {:error, Error.new(:closed)}
  end

  defp receive_entry(stream, mon, timeout) do
    do_receive(stream, mon, timeout, :timeout)
  end

  defp do_receive(%__MODULE__{tag: tag} = stream, mon, timeout, on_timeout) do
    receive do
      {^tag, {:syslog, entry}} -> {[entry], {:recv, mon}}
      {^tag, :passive} -> {[], {:pull, mon}}
      {^tag, :closed} -> await_down(stream, mon)
      {^tag, {:error, %Error{} = err}} -> raise err
      {:DOWN, ^mon, :process, _pid, reason} -> worker_down(reason, mon)
    after
      timeout -> handle_receive_timeout(stream, mon, on_timeout)
    end
  end

  defp handle_receive_timeout(_stream, mon, :halt), do: {:halt, {:recv, mon}}

  defp handle_receive_timeout(%__MODULE__{worker: worker} = stream, mon, :timeout) do
    if Process.alive?(worker) do
      raise Error.new(:timeout)
    else
      # The worker already exited, so its final events and `:DOWN` are in
      # flight in order; drain them rather than mistaking EOF or a crash for
      # a timeout.
      do_receive(stream, mon, @call_timeout, :halt)
    end
  end

  # The worker also sends `:closed` from `terminate/2` after a crash, so its
  # exit reason decides between EOF and failure. On peer EOF the worker sends
  # `:closed` before calling `transport.close/1`, so bound the wait by
  # `@stop_timeout` and kill a stalled worker directly rather than letting
  # `close/1` wait a second `@stop_timeout`. After killing, inspect `mon`'s
  # `:DOWN` so a crash right at the timeout boundary is still raised; a crash
  # that itself stalls beyond `@stop_timeout` is killed and treated as EOF.
  defp await_down(%__MODULE__{worker: worker}, mon) do
    receive do
      {:DOWN, ^mon, :process, _pid, reason} -> worker_down(reason, mon)
    after
      @stop_timeout ->
        :ok = Worker.kill(worker)

        receive do
          {:DOWN, ^mon, :process, _pid, :killed} -> {:halt, {:recv, mon}}
          {:DOWN, ^mon, :process, _pid, reason} -> worker_down(reason, mon)
        end
    end
  end

  # A worker stopped by `close/1` or its supervisor ends the stream; any other
  # exit is a failure.
  defp worker_down(reason, mon) when reason in [:normal, :noproc, :shutdown] do
    {:halt, {:recv, mon}}
  end

  defp worker_down({:shutdown, _}, mon), do: {:halt, {:recv, mon}}
  defp worker_down(reason, _mon), do: raise(Error.from_reason(reason))

  defp flush(tag) do
    receive do
      {^tag, _event} -> flush(tag)
    after
      0 -> :ok
    end
  end

  defp monitor_key(tag), do: {__MODULE__, :monitors, tag}

  defp track_monitor(tag, mon) do
    key = monitor_key(tag)
    Process.put(key, [mon | Process.get(key, [])])
    :ok
  end

  defp untrack_monitor(tag, mon) do
    key = monitor_key(tag)

    case List.delete(Process.get(key, []), mon) do
      [] -> Process.delete(key)
      rest -> Process.put(key, rest)
    end

    :ok
  end

  defp monitor_tracked?(tag, mon) do
    case Process.get(monitor_key(tag)) do
      [^mon] -> true
      mons when is_list(mons) -> mon in mons
      nil -> false
    end
  end

  defp demonitor_tracked(tag) do
    case Process.delete(monitor_key(tag)) do
      nil -> :ok
      mons -> Enum.each(mons, &Process.demonitor(&1, [:flush]))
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
