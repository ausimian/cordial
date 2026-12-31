defmodule Cordial.SyslogLawLauncher do
  @moduledoc false
  use Lynx.Recorder
  use GenServer

  alias Cordial.Server.Syslog

  @impl GenServer
  def init(_arg) do
    Process.flag(:trap_exit, true)
    {:ok, %{abnormal_exit?: false, active_workers: 0}}
  end

  def start_syslog(launcher, opts) do
    GenServer.call(launcher, {:start_syslog, opts}, :infinity)
  end

  @impl GenServer
  def handle_call({:start_syslog, opts}, _from, state) do
    case GenServer.start_link(Syslog, opts) do
      {:ok, _pid} = ok ->
        {:reply, ok, %{state | active_workers: state.active_workers + 1}}

      other ->
        {:reply, other, state}
    end
  end

  @impl GenServer
  def handle_info({:EXIT, _pid, :normal}, state) do
    {:noreply, %{state | active_workers: state.active_workers - 1}}
  end

  def handle_info({:EXIT, _pid, _reason}, state) do
    {:noreply, %{state | abnormal_exit?: true, active_workers: state.active_workers - 1}}
  end

  def handle_info(_other, state) do
    {:noreply, state}
  end
end

defmodule Cordial.SyslogLawTransportCollector do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Collector

  @impl Lynx.Collector
  def init(_arg) do
    %{
      pull_count: 0,
      non_once_setopts?: false
    }
  end

  @impl Lynx.Collector
  def collect({:call, {:setopts, _id, _tls?, :once}, :ok, _from}, history) do
    %{history | pull_count: history.pull_count + 1}
  end

  def collect({:call, {:setopts, _id, _tls?, _other}, :ok, _from}, history) do
    %{history | non_once_setopts?: true}
  end

  def collect(_event, history) do
    history
  end
end

defmodule Cordial.SyslogLawConsumer do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.Error
  alias Cordial.Server.Syslog
  alias Cordial.SyslogLawLauncher
  alias Cordial.Test.FakeTransport

  @impl Lynx.Client
  def init(%{transport: transport, launcher: launcher}, mode) do
    initial_active = initial_active_for(mode)
    max_frame_size = max_frame_size_for(mode)

    worker = open_syslog(transport, launcher, initial_active, max_frame_size)

    %{
      transport: transport,
      worker: worker,
      mode: mode,
      active: normalize_active(initial_active),
      delivered: 0,
      entries: [],
      passive_count: 0,
      closed?: worker == nil,
      granted_second?: false,
      outcome: :none
    }
  end

  # Mirrors Cordial.Syslog.open/2: connect in the caller, start an
  # unattached worker, hand the socket over, then attach.
  defp open_syslog(transport, launcher, initial_active, max_frame_size) do
    with {:ok, sock} <- FakeTransport.connect(transport, :infinity),
         {:ok, pid} <-
           SyslogLawLauncher.start_syslog(launcher,
             transport: FakeTransport,
             into: self(),
             tag: :log,
             active: initial_active,
             max_frame_size: max_frame_size
           ),
         :ok <- FakeTransport.controlling_process(sock, pid),
         :ok <- Syslog.attach(pid, sock, :infinity) do
      pid
    else
      {:error, %Error{reason: :closed}} -> nil
      {:error, :closed} -> nil
    end
  end

  @impl Lynx.Client
  def turn(%{worker: nil} = state) do
    {:stop, :normal, state}
  end

  def turn(%{mode: :reach_coalesced} = state) do
    :ok = FakeTransport.peer_send(state.transport, <<"a", 0, "b", 0>>)

    got_a? =
      receive do
        {:log, {:syslog, entry}} -> entry == "a"
      end

    got_p1? =
      receive do
        {:log, :passive} -> true
      end

    :ok = Syslog.setopts(state.worker, [active: 1], :infinity)

    got_b? =
      receive do
        {:log, {:syslog, entry}} -> entry == "b"
      end

    got_p2? =
      receive do
        {:log, :passive} -> true
      end

    :ok = Syslog.stop(state.worker, :infinity)

    got_closed? =
      receive do
        {:log, :closed} -> true
      end

    outcome =
      if got_a? and got_p1? and got_b? and got_p2? and got_closed? do
        :coalesced_ok
      else
        :failed
      end

    {:stop, :normal, %{state | outcome: outcome}}
  end

  def turn(%{mode: :reach_deferred_framing_error} = state) do
    :ok = FakeTransport.peer_send(state.transport, <<"a", 0, "b", 0, "12345", 0>>)

    got_a? =
      receive do
        {:log, {:syslog, entry}} -> entry == "a"
      end

    got_p1? =
      receive do
        {:log, :passive} -> true
      end

    :ok = Syslog.setopts(state.worker, [active: 1], :infinity)

    got_b? =
      receive do
        {:log, {:syslog, entry}} -> entry == "b"
      end

    got_p2? =
      receive do
        {:log, :passive} -> true
      end

    got_err? =
      receive do
        {:log, {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}}} -> true
      end

    outcome =
      if got_a? and got_p1? and got_b? and got_p2? and got_err? do
        :deferred_error_ok
      else
        :failed
      end

    {:stop, :normal, %{state | outcome: outcome}}
  end

  def turn(%{mode: :reach_crash} = state) do
    {:stop, :crashed, %{state | outcome: :crashed}}
  end

  def turn(%{mode: :passive_backpressure} = state) do
    state = drain_messages(state)

    if state.delivered != 0 do
      :erlang.error({:delivered_while_passive, state.delivered})
    end

    choices do
      :set_false ->
        _res = Syslog.setopts(state.worker, [active: false], :infinity)
        {:ok, drain_messages(state)}

      :set_zero ->
        _res = Syslog.setopts(state.worker, [active: 0], :infinity)
        {:ok, drain_messages(state)}

      :stop ->
        :ok = Syslog.stop(state.worker, :infinity)
        {:stop, :normal, drain_messages(state)}

      :crash ->
        {:stop, :crashed, state}
    end
  end

  def turn(%{mode: :coalesced_backpressure} = state) do
    state = drain_messages(state)

    choices do
      :grant_one when not state.granted_second? and state.delivered == 1 ->
        case Syslog.setopts(state.worker, [active: 1], :infinity) do
          :ok ->
            next = %{state | active: apply_set_active(state.active, 1), granted_second?: true}
            {:ok, drain_messages(next)}

          {:error, _err} ->
            {:ok, drain_messages(state)}
        end

      :set_zero ->
        case Syslog.setopts(state.worker, [active: 0], :infinity) do
          :ok ->
            drained = drain_messages(state)
            {:ok, %{drained | active: false}}

          {:error, _err} ->
            {:ok, drain_messages(state)}
        end

      :set_false ->
        case Syslog.setopts(state.worker, [active: false], :infinity) do
          :ok ->
            drained = drain_messages(state)
            {:ok, %{drained | active: false}}

          {:error, _err} ->
            {:ok, drain_messages(state)}
        end

      :stop ->
        :ok = Syslog.stop(state.worker, :infinity)
        {:stop, :normal, drain_messages(state)}

      :crash ->
        {:stop, :crashed, state}
    end
  end

  def turn(%{mode: :deferred_framing_error_safety} = state) do
    state = drain_messages(state)

    choices do
      :active_once ->
        {:ok, call_setopts(state, :once)}

      :active_zero ->
        {:ok, call_setopts(state, 0)}

      :active_false ->
        {:ok, call_setopts(state, false)}

      :stop ->
        :ok = Syslog.stop(state.worker, :infinity)
        {:stop, :normal, drain_messages(state)}

      :crash ->
        {:stop, :crashed, state}
    end
  end

  def turn(%{mode: :credit_safety} = state) do
    state = drain_messages(state)

    choices do
      :active_once ->
        {:ok, call_setopts(state, :once)}

      :active_two ->
        {:ok, call_setopts(state, 2)}

      :active_zero ->
        {:ok, call_setopts(state, 0)}

      :active_false ->
        {:ok, call_setopts(state, false)}

      :active_true ->
        {:ok, call_setopts(state, true)}

      :stop ->
        :ok = Syslog.stop(state.worker, :infinity)
        {:stop, :normal, drain_messages(state)}

      :crash ->
        {:stop, :crashed, state}
    end
  end

  defp initial_active_for(:reach_coalesced), do: 1
  defp initial_active_for(:reach_deferred_framing_error), do: 1
  defp initial_active_for(:reach_crash), do: :once
  defp initial_active_for(:passive_backpressure), do: false
  defp initial_active_for(:coalesced_backpressure), do: 1
  defp initial_active_for(:credit_safety), do: :once
  defp initial_active_for(:deferred_framing_error_safety), do: :once

  defp max_frame_size_for(:reach_deferred_framing_error), do: 4
  defp max_frame_size_for(:deferred_framing_error_safety), do: 4
  defp max_frame_size_for(_mode), do: 1_048_576

  defp normalize_active(0), do: false
  defp normalize_active(mode), do: mode

  defp apply_set_active(_current, 0), do: false

  defp apply_set_active(current, mode)
       when is_integer(current) and current > 0 and is_integer(mode) and mode > 0 do
    current + mode
  end

  defp apply_set_active(_current, mode), do: mode

  # Sends `{:setopts, [active: mode]}` using the GenServer call wire format and
  # receives messages in strict BEAM FIFO order up to the call reply. Unlike
  # `GenServer.call/3` (whose selective receive skips past `{:log, ...}`
  # messages and merges pre- and post-setopts deliveries), FIFO draining
  # separates messages sent before `handle_call/3` (charged to the previous
  # grant) from messages sent during or after `handle_call/3` (charged to the
  # new grant). Because `Machine.Syslog` only leaves entries queued when
  # `active == false`, any entry arriving before the reply once the previous
  # grant is exhausted must have been emitted during `handle_call({:setopts, ...})`
  # and is charged against the new grant when the reply arrives.
  defp call_setopts(state, mode) do
    mref = Process.monitor(state.worker)
    Kernel.send(state.worker, {:"$gen_call", {self(), mref}, {:setopts, [active: mode]}})
    await_setopts_reply(state, mref, mode, 0)
  end

  defp await_setopts_reply(state, mref, mode, during_count) do
    receive do
      {^mref, :ok} ->
        Process.demonitor(mref, [:flush])
        next_active = apply_set_active(state.active, mode)
        next_state = charge_during_deliveries(%{state | active: next_active}, during_count)
        drain_messages(next_state)

      {^mref, {:error, _err}} ->
        Process.demonitor(mref, [:flush])
        next_active = apply_set_active(state.active, mode)
        charged = charge_during_deliveries(%{state | active: next_active}, during_count)
        drain_messages(%{charged | active: false})

      {:DOWN, ^mref, :process, _pid, _reason} ->
        if during_count > 0 do
          :erlang.error({:credit_exceeded_before_down, during_count})
        end

        drain_messages(%{state | active: false})

      {:log, {:syslog, entry}} when is_binary(entry) ->
        if state.closed? do
          :erlang.error(:syslog_after_close)
        end

        case state.active do
          false ->
            await_setopts_reply(
              %{state | delivered: state.delivered + 1, entries: [entry | state.entries]},
              mref,
              mode,
              during_count + 1
            )

          _has_credit ->
            await_setopts_reply(consume_credit(state, entry), mref, mode, during_count)
        end

      {:log, :passive} ->
        if state.closed? do
          :erlang.error(:passive_after_close)
        end

        await_setopts_reply(
          %{state | passive_count: state.passive_count + 1},
          mref,
          mode,
          during_count
        )

      {:log, :closed} ->
        if state.closed? do
          :erlang.error(:duplicate_close)
        end

        await_setopts_reply(%{state | closed?: true}, mref, mode, during_count)

      {:log, {:error, %Error{}}} ->
        if state.closed? do
          :erlang.error(:duplicate_terminal_error)
        end

        await_setopts_reply(%{state | closed?: true}, mref, mode, during_count)

      other ->
        :erlang.error({:unexpected_syslog_message, other})
    end
  end

  defp consume_credit(%{active: false} = state, _entry) do
    :erlang.error({:credit_exceeded, state.delivered + 1, :passive})
  end

  defp consume_credit(%{active: :once} = state, entry) do
    %{state | active: false, delivered: state.delivered + 1, entries: [entry | state.entries]}
  end

  defp consume_credit(%{active: 1} = state, entry) do
    %{state | active: false, delivered: state.delivered + 1, entries: [entry | state.entries]}
  end

  defp consume_credit(%{active: n} = state, entry) when is_integer(n) and n > 1 do
    %{state | active: n - 1, delivered: state.delivered + 1, entries: [entry | state.entries]}
  end

  defp consume_credit(%{active: true} = state, entry) do
    %{state | delivered: state.delivered + 1, entries: [entry | state.entries]}
  end

  defp charge_during_deliveries(state, 0), do: state

  defp charge_during_deliveries(%{active: false} = state, count) when count > 0 do
    :erlang.error({:credit_exceeded, state.delivered, :passive})
  end

  defp charge_during_deliveries(%{active: :once} = state, 1) do
    %{state | active: false}
  end

  defp charge_during_deliveries(%{active: :once} = state, count) when count > 1 do
    :erlang.error({:credit_exceeded, state.delivered, :once})
  end

  defp charge_during_deliveries(%{active: n} = state, count)
       when is_integer(n) and n > 0 and count > 0 do
    cond do
      count > n -> :erlang.error({:credit_exceeded, state.delivered, n})
      count == n -> %{state | active: false}
      true -> %{state | active: n - count}
    end
  end

  defp charge_during_deliveries(%{active: true} = state, _count), do: state

  defp drain_messages(state) do
    receive do
      {:log, {:syslog, entry}} when is_binary(entry) ->
        if state.closed? do
          :erlang.error(:syslog_after_close)
        end

        drain_messages(consume_credit(state, entry))

      {:log, :passive} ->
        if state.closed? do
          :erlang.error(:passive_after_close)
        end

        drain_messages(%{state | passive_count: state.passive_count + 1})

      {:log, :closed} ->
        if state.closed? do
          :erlang.error(:duplicate_close)
        end

        drain_messages(%{state | closed?: true})

      {:log, {:error, %Error{}}} ->
        if state.closed? do
          :erlang.error(:duplicate_terminal_error)
        end

        drain_messages(%{state | closed?: true})

      other ->
        :erlang.error({:unexpected_syslog_message, other})
    after
      0 -> state
    end
  end
end

defmodule Cordial.SyslogLawSink do
  @moduledoc false
  use Lynx.Recorder
  use GenServer

  alias Cordial.Server.Syslog
  alias Cordial.Test.FakeTransport

  @impl GenServer
  def init(_arg) do
    {:ok,
     %{
       worker: nil,
       transport: nil,
       opener_mon: nil,
       got_entry?: false,
       closed?: false,
       unexpected_msg?: false
     }}
  end

  def handoff(sink, worker, transport) do
    GenServer.call(sink, {:handoff, worker, transport}, :infinity)
  end

  @impl GenServer
  def handle_call({:handoff, worker, transport}, {opener_pid, _ref}, state) do
    opener_mon = Process.monitor(opener_pid)
    {:reply, :ok, %{state | worker: worker, transport: transport, opener_mon: opener_mon}}
  end

  @impl GenServer
  def handle_info({:DOWN, mon, :process, _pid, _reason}, %{opener_mon: mon} = state) do
    :ok = FakeTransport.peer_send(state.transport, <<"after", 0>>)
    {:noreply, %{state | opener_mon: nil}}
  end

  def handle_info({:log, {:syslog, "after"}}, %{worker: worker} = state)
      when worker != nil do
    :ok = Syslog.stop(worker, :infinity)
    {:noreply, %{state | got_entry?: true}}
  end

  def handle_info({:log, :closed}, %{worker: worker} = state) when worker != nil do
    {:noreply, %{state | closed?: true}}
  end

  def handle_info(_other, state) do
    {:noreply, %{state | unexpected_msg?: true}}
  end
end

defmodule Cordial.SyslogLawOpener do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.Server.Syslog
  alias Cordial.SyslogLawLauncher
  alias Cordial.SyslogLawSink
  alias Cordial.Test.FakeTransport

  @impl Lynx.Client
  def init(%{transport: transport, launcher: launcher, sink: sink}, mode) do
    %{transport: transport, launcher: launcher, sink: sink, mode: mode}
  end

  @impl Lynx.Client
  def turn(%{mode: :crash_before_attach} = state) do
    {:ok, sock} = FakeTransport.connect(state.transport, :infinity)

    {:ok, worker} =
      SyslogLawLauncher.start_syslog(state.launcher,
        transport: FakeTransport,
        into: state.sink,
        opener: self(),
        tag: :log,
        active: :once
      )

    :ok = FakeTransport.controlling_process(sock, worker)
    {:stop, :crashed, state}
  end

  def turn(%{mode: :attach_then_exit} = state) do
    {:ok, sock} = FakeTransport.connect(state.transport, :infinity)

    {:ok, worker} =
      SyslogLawLauncher.start_syslog(state.launcher,
        transport: FakeTransport,
        into: state.sink,
        opener: self(),
        tag: :log,
        active: :once
      )

    :ok = FakeTransport.controlling_process(sock, worker)
    :ok = Syslog.attach(worker, sock, :infinity)
    :ok = SyslogLawSink.handoff(state.sink, worker, state.transport)
    {:stop, :normal, state}
  end
end

defmodule Cordial.SyslogServerLawsTest do
  use ExUnit.Case, async: false
  use Lynx.Case

  @moduletag timeout: 300_000

  alias Cordial.{
    SyslogLawConsumer,
    SyslogLawLauncher,
    SyslogLawOpener,
    SyslogLawSink,
    SyslogLawTransportCollector
  }

  alias Cordial.Test.{FakeDevicePeer, FakeTransport}

  @doc false
  def settled_cleanly?(servers) do
    match?(
      %{
        launcher: [%{state: %{abnormal_exit?: false, active_workers: 0}}],
        transport: [%{state: %{connections: []}}]
      },
      servers
    )
  end

  @doc false
  def consumer_outcome?(clients, expected) do
    match?([%{state: %{outcome: ^expected}}], clients)
  end

  laws "Server.Syslog" do
    postlude "postlude/syslog_server"
    termination_suffix &Cordial.Wire.Buffer.drain/4, ~LEAN"partial_fixpoint"

    dynamic &FakeTransport.connect/2
    dynamic &FakeTransport.send/3
    dynamic &FakeTransport.recv/3
    dynamic &FakeTransport.setopts/2
    dynamic &FakeTransport.controlling_process/2
    dynamic &FakeTransport.upgrade_tls/3
    dynamic &FakeTransport.close/1
    dynamic &FakeTransport.handle_msg/2

    cutoff Cordial.Wire.MuxFrame
    cutoff Cordial.Wire.LengthFrame
    cutoff Cordial.Wire.AFCFrame

    # Delivery & coalesced-chunk backpressure sanity law: confirms a coalesced
    # chunk delivers FIFO entries under integer credit, emits :passive on
    # exhaustion, and drains the buffered second entry with only 1 socket pull.
    server_law syslog_delivers_coalesced_credit_and_passive,
      servers: [
        transport: {FakeTransport, []},
        launcher: {SyslogLawLauncher, []}
      ],
      clients: [
        consumer: {SyslogLawConsumer, :reach_coalesced}
      ],
      bound: [turns: 1, instances: 1],
      history: {SyslogLawTransportCollector, nil},
      invariants: [
        launcher: not state.abnormal_exit?,
        transport: history.pull_count <= 1 and not history.non_once_setopts?
      ],
      ensures:
        consumer_outcome?(clients.consumer, :coalesced_ok) and
          settled_cleanly?(servers) and
          match?([%{history: %{pull_count: 1, non_once_setopts?: false}}], servers.transport),
      trust: :native,
      proof: ~LEAN"""
      syslog_server_check
      """

    # Consumer crash cleanup: crashing consumer immediately closes the
    # transport connection and shuts down Server.Syslog cleanly with zero
    # leaked processes or abnormal exits.
    server_law syslog_consumer_crash_closes_transport_and_stops,
      servers: [
        transport: {FakeTransport, []},
        launcher: {SyslogLawLauncher, []}
      ],
      clients: [
        peer:
          {FakeDevicePeer,
           [
             unsolicited: [<<"a", 0>>],
             allow_reply?: true,
             allow_delay?: true,
             allow_tls_fail?: false,
             allow_drop?: true
           ]},
        consumer: {SyslogLawConsumer, :reach_crash}
      ],
      bound: [turns: 1, instances: 1],
      history: {SyslogLawTransportCollector, nil},
      invariants: [
        launcher: not state.abnormal_exit?,
        transport: not history.non_once_setopts?
      ],
      ensures: settled_cleanly?(servers),
      trust: :native,
      proof: ~LEAN"""
      syslog_server_check
      """

    # Passive backpressure: starting with active: false and only ever setting
    # active: false / active: 0 never issues any transport setopts pull, and
    # always closes the transport and stops cleanly on stop/crash/peer-drop.
    server_law syslog_passive_never_pulls_socket,
      servers: [
        transport: {FakeTransport, []},
        launcher: {SyslogLawLauncher, []}
      ],
      clients: [
        peer:
          {FakeDevicePeer,
           [
             unsolicited: [<<"a", 0, "b", 0>>],
             allow_reply?: true,
             allow_delay?: true,
             allow_tls_fail?: false,
             allow_drop?: true
           ]},
        consumer: {SyslogLawConsumer, :passive_backpressure}
      ],
      bound: [turns: 2, instances: 1],
      history: {SyslogLawTransportCollector, nil},
      invariants: [
        launcher: not state.abnormal_exit?,
        transport: history.pull_count == 0 and not history.non_once_setopts?
      ],
      ensures: settled_cleanly?(servers),
      trust: :native,
      proof: ~LEAN"""
      syslog_server_check
      """

    # Coalesced-chunk backpressure: starting with active: 1 on a 2-entry
    # coalesced chunk never pulls the transport a second time when draining
    # the locally buffered entry or switching passive.
    server_law syslog_coalesced_queue_drains_without_extra_pull,
      servers: [
        transport: {FakeTransport, []},
        launcher: {SyslogLawLauncher, []}
      ],
      clients: [
        peer:
          {FakeDevicePeer,
           [
             unsolicited: [<<"a", 0, "b", 0>>],
             allow_reply?: true,
             allow_delay?: true,
             allow_tls_fail?: false,
             allow_drop?: true
           ]},
        consumer: {SyslogLawConsumer, :coalesced_backpressure}
      ],
      bound: [turns: 2, instances: 1],
      history: {SyslogLawTransportCollector, nil},
      invariants: [
        launcher: not state.abnormal_exit?,
        transport: history.pull_count <= 1 and not history.non_once_setopts?
      ],
      ensures: settled_cleanly?(servers),
      trust: :native,
      proof: ~LEAN"""
      syslog_server_check
      """

    # Bounded credit conservation, active-mode transitions, and cleanup:
    # consumer exercises active: :once / 2 / 0 / false / true, stop, and crash
    # against a nondeterministic peer sending coalesced chunks, delaying, or
    # dropping the connection.
    server_law syslog_bounded_credit_conservation_and_cleanup,
      servers: [
        transport: {FakeTransport, []},
        launcher: {SyslogLawLauncher, []}
      ],
      clients: [
        peer:
          {FakeDevicePeer,
           [
             unsolicited: [<<"a", 0, "b", 0>>, <<"c", 0>>],
             allow_reply?: true,
             allow_delay?: true,
             allow_tls_fail?: false,
             allow_drop?: true
           ]},
        consumer: {SyslogLawConsumer, :credit_safety}
      ],
      bound: [turns: 2, instances: 1],
      history: {SyslogLawTransportCollector, nil},
      invariants: [
        launcher: not state.abnormal_exit?,
        transport: not history.non_once_setopts?
      ],
      ensures: settled_cleanly?(servers),
      trust: :native,
      proof: ~LEAN"""
      syslog_server_check
      """

    # Opener crash before attach/3: when `:into` is a separate long-lived
    # consumer, an opener dying after child startup and socket ownership
    # transfer stops the unattached worker cleanly and closes the socket
    # without notifying `:into`.
    server_law syslog_opener_crash_before_attach_cleans_up_silently,
      servers: [
        transport: {FakeTransport, []},
        launcher: {SyslogLawLauncher, []},
        sink: {SyslogLawSink, []}
      ],
      clients: [
        opener: {SyslogLawOpener, :crash_before_attach}
      ],
      bound: [turns: 1, instances: 1],
      history: {SyslogLawTransportCollector, nil},
      invariants: [
        launcher: not state.abnormal_exit?,
        sink: not state.unexpected_msg?,
        transport: history.pull_count == 0 and not history.non_once_setopts?
      ],
      ensures:
        settled_cleanly?(servers) and
          match?([%{state: %{unexpected_msg?: false}}], servers.sink),
      trust: :native,
      proof: ~LEAN"""
      syslog_server_check
      """

    # Opener exit after attach/3: once `attach/3` completes, the temporary
    # opener monitor is cleared and opener exit leaves the worker alive and
    # delivering to the long-lived `:into` consumer.
    server_law syslog_opener_exit_after_attach_leaves_consumer_in_charge,
      servers: [
        transport: {FakeTransport, []},
        launcher: {SyslogLawLauncher, []},
        sink: {SyslogLawSink, []}
      ],
      clients: [
        opener: {SyslogLawOpener, :attach_then_exit}
      ],
      bound: [turns: 1, instances: 1],
      history: {SyslogLawTransportCollector, nil},
      invariants: [
        launcher: not state.abnormal_exit?,
        sink: not state.unexpected_msg?,
        transport: history.pull_count <= 1 and not history.non_once_setopts?
      ],
      ensures:
        settled_cleanly?(servers) and
          match?(
            [%{state: %{got_entry?: true, closed?: true, unexpected_msg?: false}}],
            servers.sink
          ),
      trust: :native,
      proof: ~LEAN"""
      syslog_server_check
      """

    # Deferred framing error delivery: a coalesced chunk with two valid prefix
    # entries followed by an oversized entry under active: 1 delivers "a" +
    # :passive, closes the socket without re-arming, drains "b" + :passive +
    # {:error, frame_too_large} on the next credit grant, and stops cleanly.
    server_law syslog_deferred_framing_error_drains_prefix_without_extra_pull,
      servers: [
        transport: {FakeTransport, []},
        launcher: {SyslogLawLauncher, []}
      ],
      clients: [
        consumer: {SyslogLawConsumer, :reach_deferred_framing_error}
      ],
      bound: [turns: 1, instances: 1],
      history: {SyslogLawTransportCollector, nil},
      invariants: [
        launcher: not state.abnormal_exit?,
        transport: history.pull_count <= 1 and not history.non_once_setopts?
      ],
      ensures:
        consumer_outcome?(clients.consumer, :deferred_error_ok) and
          settled_cleanly?(servers) and
          match?([%{history: %{pull_count: 1, non_once_setopts?: false}}], servers.transport),
      trust: :native,
      proof: ~LEAN"""
      syslog_server_check
      """

    # Bounded credit safety and cleanup under a deferred framing error:
    # exercises active: :once / 0 / false, stop, and crash while draining valid
    # prefix entries before a trailing oversized entry.
    server_law syslog_deferred_framing_error_credit_and_cleanup,
      servers: [
        transport: {FakeTransport, []},
        launcher: {SyslogLawLauncher, []}
      ],
      clients: [
        peer:
          {FakeDevicePeer,
           [
             unsolicited: [<<"a", 0, "b", 0, "12345", 0>>],
             allow_reply?: true,
             allow_delay?: true,
             allow_tls_fail?: false,
             allow_drop?: true
           ]},
        consumer: {SyslogLawConsumer, :deferred_framing_error_safety}
      ],
      bound: [turns: 2, instances: 1],
      history: {SyslogLawTransportCollector, nil},
      invariants: [
        launcher: not state.abnormal_exit?,
        transport: history.pull_count <= 1 and not history.non_once_setopts?
      ],
      ensures: settled_cleanly?(servers),
      trust: :native,
      proof: ~LEAN"""
      syslog_server_check
      """
  end
end
