defmodule Cordial.MonitorLawDirectTransport do
  @moduledoc false
  @behaviour Cordial.Transport

  use Lynx.Recorder

  @impl Cordial.Transport
  def connect(:direct), do: {:ok, :direct_sock}
  def connect(other), do: {:error, {:invalid_endpoint, other}}

  @impl Cordial.Transport
  def send(:direct_sock, {:tuple_frame, %{tag: 1, payload: %{"MessageType" => msg_type}}}) do
    if msg_type == "Listen" do
      ack = {:tuple_frame, %{tag: 1, payload: %{"MessageType" => "Result", "Number" => 0}}}
      Kernel.send(self(), {:direct_transport, :direct_sock, {:data, ack}})
    end

    :ok
  end

  def send(:direct_sock, _frame), do: :ok
  def send(_sock, _frame), do: {:error, :invalid_socket}

  @impl Cordial.Transport
  def recv(_sock, _len, _timeout), do: {:error, :unsupported}

  @impl Cordial.Transport
  def setopts(:direct_sock, _opts), do: :ok
  def setopts(_sock, _opts), do: {:error, :invalid_socket}

  @impl Cordial.Transport
  def controlling_process(:direct_sock, _pid), do: :ok
  def controlling_process(_sock, _pid), do: {:error, :invalid_socket}

  @impl Cordial.Transport
  def upgrade_tls(_sock, _creds), do: {:error, :unsupported}

  @impl Cordial.Transport
  def close(_sock), do: :ok

  @impl Cordial.Transport
  def handle_msg({:direct_transport, :direct_sock, {:data, frame}}, :direct_sock),
    do: {:data, frame}

  def handle_msg({:direct_transport, :direct_sock, :closed}, :direct_sock), do: :closed

  def handle_msg({:direct_transport, :direct_sock, {:error, reason}}, :direct_sock),
    do: {:error, reason}

  def handle_msg(_msg, _sock), do: :ignore

  def push(monitor, frame) do
    Kernel.send(monitor, {:direct_transport, :direct_sock, {:data, frame}})
    :ok
  end

  def drop(monitor) do
    Kernel.send(monitor, {:direct_transport, :direct_sock, :closed})
    :ok
  end
end

defmodule Cordial.MonitorLawClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.{Device, Error, MonitorLawDirectTransport}
  alias Cordial.Server.Monitor

  @attach_dev1 {:tuple_frame,
                %{
                  tag: 0,
                  payload: %{
                    "MessageType" => "Attached",
                    "DeviceID" => 1,
                    "Properties" => %{
                      "SerialNumber" => "UDID-1",
                      "ConnectionType" => "USB"
                    }
                  }
                }}

  @detach_dev1 {:tuple_frame,
                %{
                  tag: 0,
                  payload: %{
                    "MessageType" => "Detached",
                    "DeviceID" => 1
                  }
                }}

  @impl Lynx.Client
  def init(%{monitor: monitor}, opts) when is_list(opts) do
    %{
      monitor: monitor,
      tag: get_opt(opts, :tag, :sub),
      subscribed?: false,
      event_step: get_opt(opts, :event_step, :attach),
      allow_dup?: get_opt(opts, :allow_dup?, true),
      allow_drop?: get_opt(opts, :allow_drop?, false),
      allow_crash?: get_opt(opts, :allow_crash?, true)
    }
  end

  @impl Lynx.Client
  def turn(%{subscribed?: false} = state) do
    assert_no_post_unsubscribe_delivery(state.tag)

    choices do
      :subscribe ->
        case Monitor.subscribe(state.monitor, state.tag, :infinity) do
          {:ok, _devices} ->
            {:ok, %{state | subscribed?: true}}

          {:error, _err} ->
            {:ok, state}
        end

      :emit_event when state.event_step == :emit ->
        case Monitor.devices(state.monitor, :infinity) do
          {:ok, []} ->
            :ok = MonitorLawDirectTransport.push(state.monitor, @attach_dev1)
            {:ok, %{state | event_step: :done}}

          {:ok, _devices} ->
            :ok = MonitorLawDirectTransport.push(state.monitor, @detach_dev1)
            {:ok, %{state | event_step: :done}}

          {:error, _err} ->
            {:ok, %{state | event_step: :done}}
        end

      :drop when state.allow_drop? ->
        :ok = MonitorLawDirectTransport.drop(state.monitor)
        {:ok, %{state | allow_drop?: false, event_step: :done}}
    end
  end

  def turn(%{subscribed?: true} = state) do
    drain_subscribed(state.tag)

    choices do
      :unsubscribe ->
        :ok = Monitor.unsubscribe(state.monitor, state.tag, :infinity)
        # Erlang preserves point-to-point FIFO ordering from Monitor to this
        # subscriber, so any notification sent before handle_call(:unsubscribe)
        # is already queued ahead of the :ok reply. Draining here guarantees
        # any later {tag, _} message is a post-unsubscribe delivery bug.
        drain_subscribed(state.tag)
        {:ok, %{state | subscribed?: false}}

      :dup_subscribe when state.allow_dup? ->
        _res = Monitor.subscribe(state.monitor, state.tag, :infinity)
        {:ok, state}

      :crash when state.allow_crash? ->
        {:stop, :crashed, state}
    end
  end

  defp assert_no_post_unsubscribe_delivery(tag) do
    receive do
      {msg_tag, _unexpected} ->
        if msg_tag == tag do
          :erlang.error({:post_unsubscribe_delivery, tag})
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end
    after
      0 -> :ok
    end
  end

  defp drain_subscribed(tag) do
    receive do
      {msg_tag, {:attached, %Device{}}} ->
        if msg_tag == tag do
          drain_subscribed(tag)
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end

      {msg_tag, {:detached, %Device{}}} ->
        if msg_tag == tag do
          drain_subscribed(tag)
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end

      {msg_tag, :closed} ->
        if msg_tag == tag do
          drain_subscribed(tag)
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end

      {msg_tag, {:error, %Error{}}} ->
        if msg_tag == tag do
          drain_subscribed(tag)
        else
          :erlang.error({:unexpected_tag, msg_tag})
        end

      {msg_tag, unexpected} ->
        :erlang.error({:unexpected_notification, msg_tag, unexpected})
    after
      0 -> :ok
    end
  end

  defp get_opt([], _key, default), do: default
  defp get_opt([{key, val} | _rest], key, _default), do: val
  defp get_opt([_other | rest], key, default), do: get_opt(rest, key, default)
end

defmodule Cordial.MonitorLawMultiTagClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.Server.Monitor

  @impl Lynx.Client
  def init(%{monitor: monitor}, _arg) do
    %{monitor: monitor, t1?: false, t2?: false}
  end

  @impl Lynx.Client
  def turn(state) do
    choices do
      :sub_both when not state.t1? and not state.t2? ->
        {:ok, _} = Monitor.subscribe(state.monitor, :t1, :infinity)
        {:ok, _} = Monitor.subscribe(state.monitor, :t2, :infinity)
        {:ok, %{state | t1?: true, t2?: true}}

      :sub_t1 when not state.t1? ->
        {:ok, _} = Monitor.subscribe(state.monitor, :t1, :infinity)
        {:ok, %{state | t1?: true}}

      :sub_t2 when not state.t2? ->
        {:ok, _} = Monitor.subscribe(state.monitor, :t2, :infinity)
        {:ok, %{state | t2?: true}}

      :unsub_t1 when state.t1? ->
        :ok = Monitor.unsubscribe(state.monitor, :t1, :infinity)
        {:ok, %{state | t1?: false}}

      :crash ->
        {:stop, :crashed, state}
    end
  end
end

defmodule Cordial.MonitorLawReachClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.{Device, Error, MonitorLawDirectTransport}
  alias Cordial.Server.Monitor

  @attach_dev1 {:tuple_frame,
                %{
                  tag: 0,
                  payload: %{
                    "MessageType" => "Attached",
                    "DeviceID" => 1,
                    "Properties" => %{
                      "SerialNumber" => "UDID-1",
                      "ConnectionType" => "USB"
                    }
                  }
                }}

  @detach_dev1 {:tuple_frame,
                %{
                  tag: 0,
                  payload: %{
                    "MessageType" => "Detached",
                    "DeviceID" => 1
                  }
                }}

  @impl Lynx.Client
  def init(%{monitor: monitor}, _arg) do
    %{monitor: monitor, saw_attached?: false, saw_detached?: false}
  end

  @impl Lynx.Client
  def turn(state) do
    {:ok, []} = Monitor.subscribe(state.monitor, :reach, :infinity)
    :ok = MonitorLawDirectTransport.push(state.monitor, @attach_dev1)
    :ok = MonitorLawDirectTransport.push(state.monitor, @detach_dev1)

    saw_attached? =
      receive do
        {:reach, {:attached, %Device{id: 1, udid: udid}}} -> udid == "UDID-1"
      end

    saw_detached? =
      receive do
        {:reach, {:detached, %Device{id: 1, udid: udid}}} -> udid == "UDID-1"
      end

    :ok = Monitor.unsubscribe(state.monitor, :reach, :infinity)

    {:stop, :normal, %{state | saw_attached?: saw_attached?, saw_detached?: saw_detached?}}
  end
end

defmodule Cordial.MonitorLawCloseReachClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.MonitorLawDirectTransport
  alias Cordial.Server.Monitor

  @impl Lynx.Client
  def init(%{monitor: monitor}, _arg) do
    %{monitor: monitor, saw_closed?: false}
  end

  @impl Lynx.Client
  def turn(state) do
    {:ok, []} = Monitor.subscribe(state.monitor, :close_reach, :infinity)
    :ok = MonitorLawDirectTransport.drop(state.monitor)

    saw_closed? =
      receive do
        {:close_reach, :closed} -> true
      end

    {:stop, :normal, %{state | saw_closed?: saw_closed?}}
  end
end

defmodule Cordial.MonitorLawCollector do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Collector

  alias Cordial.Machine.DeviceRegistry

  @impl Lynx.Collector
  def init(initial_phase) do
    %{
      phase: initial_phase,
      registry: DeviceRegistry.new(),
      subscribers: [],
      snapshot_ok?: true
    }
  end

  @impl Lynx.Collector
  def collect({:call, {:subscribe, tag}, {:ok, devices}, {pid, _ref}}, history) do
    ok? = history.snapshot_ok? and devices == DeviceRegistry.list(history.registry)

    next_subs =
      if has_pair?(history.subscribers, pid, tag) do
        history.subscribers
      else
        [{pid, tag} | history.subscribers]
      end

    %{history | subscribers: next_subs, snapshot_ok?: ok?}
  end

  def collect({:call, :devices, {:ok, devices}, _from}, history) do
    ok? = history.snapshot_ok? and devices == DeviceRegistry.list(history.registry)
    %{history | snapshot_ok?: ok?}
  end

  def collect({:call, {:unsubscribe, tag}, :ok, {pid, _ref}}, history) do
    %{history | subscribers: remove_pair(history.subscribers, pid, tag)}
  end

  def collect({:info, {:DOWN, _ref, :process, pid, _reason}, _sender}, history) do
    %{history | subscribers: remove_pid(history.subscribers, pid)}
  end

  def collect(
        {:info,
         {:direct_transport, :direct_sock,
          {:data, {:tuple_frame, %{tag: 1, payload: %{"MessageType" => msg_type, "Number" => 0}}}}},
         _sender},
        %{phase: :starting} = history
      ) do
    if msg_type == "Result" do
      %{history | phase: :listening}
    else
      history
    end
  end

  def collect(
        {:info, {:direct_transport, :direct_sock, {:data, {:tuple_frame, %{payload: payload}}}},
         _sender},
        %{phase: :listening} = history
      )
      when is_map(payload) do
    next_reg =
      case DeviceRegistry.apply_event(history.registry, payload) do
        {:attached, _dev, reg} -> reg
        {:detached, _dev, reg} -> reg
        {:ignore, reg} -> reg
      end

    %{history | registry: next_reg}
  end

  def collect({:info, {:direct_transport, :direct_sock, :closed}, _sender}, history) do
    %{history | phase: :closed, subscribers: []}
  end

  def collect({:info, {:direct_transport, :direct_sock, {:error, _reason}}, _sender}, history) do
    %{history | phase: :closed, subscribers: []}
  end

  def collect(_event, history) do
    history
  end

  defp has_pair?([], _pid, _tag), do: false
  defp has_pair?([{pid, tag} | _rest], pid, tag), do: true
  defp has_pair?([_other | rest], pid, tag), do: has_pair?(rest, pid, tag)

  defp remove_pair([], _pid, _tag), do: []
  defp remove_pair([{pid, tag} | rest], pid, tag), do: rest
  defp remove_pair([entry | rest], pid, tag), do: [entry | remove_pair(rest, pid, tag)]

  defp remove_pid([], _pid), do: []
  defp remove_pid([{pid, _tag} | rest], pid), do: remove_pid(rest, pid)
  defp remove_pid([entry | rest], pid), do: [entry | remove_pid(rest, pid)]
end

defmodule Cordial.MonitorLawsTest do
  use ExUnit.Case, async: false
  use Lynx.Case

  @moduletag timeout: 300_000

  alias Cordial.{
    MonitorLawClient,
    MonitorLawCloseReachClient,
    MonitorLawCollector,
    MonitorLawDirectTransport,
    MonitorLawMultiTagClient,
    MonitorLawReachClient
  }

  alias Cordial.Server.Monitor
  alias Cordial.Test.TupleCodec

  @direct_monitor_opts [
    transport: MonitorLawDirectTransport,
    codec: TupleCodec,
    endpoint: :direct
  ]

  @doc false
  def strip_refs([]), do: []
  def strip_refs([{pid, tag, _ref} | rest]), do: [{pid, tag} | strip_refs(rest)]

  @doc false
  def valid_entries?([]), do: true

  def valid_entries?([{pid, _tag, ref} | rest]) do
    is_pid(pid) and is_reference(ref) and valid_entries?(rest)
  end

  def valid_entries?(_), do: false

  @doc false
  def unique_pairs?([]), do: true

  def unique_pairs?([{pid, tag, _ref} | rest]) do
    not contains_pair?(rest, pid, tag) and unique_pairs?(rest)
  end

  @doc false
  def contains_pair?([], _pid, _tag), do: false
  def contains_pair?([{pid, tag, _ref} | _rest], pid, tag), do: true
  def contains_pair?([_other | rest], pid, tag), do: contains_pair?(rest, pid, tag)

  @doc false
  def consistent?(state, history) do
    history.snapshot_ok? and
      state.phase == history.phase and
      state.registry == history.registry and
      valid_entries?(state.subscribers) and
      unique_pairs?(state.subscribers) and
      strip_refs(state.subscribers) == history.subscribers
  end

  @doc false
  def no_leaks?([%{state: state, history: history}]) do
    state.subscribers == [] and history.subscribers == [] and history.snapshot_ok?
  end

  @doc false
  def closed_delivered?(
        [%{state: %{saw_closed?: true}}],
        [%{state: %{phase: :closed, subscribers: []}}]
      ),
      do: true

  def closed_delivered?(_clients, _servers), do: false

  laws "Server.Monitor" do
    postlude "postlude/monitor"

    dynamic &MonitorLawDirectTransport.connect/1
    dynamic &MonitorLawDirectTransport.send/2
    dynamic &MonitorLawDirectTransport.setopts/2
    dynamic &MonitorLawDirectTransport.close/1
    dynamic &MonitorLawDirectTransport.handle_msg/2

    dynamic &TupleCodec.encode/1
    dynamic &TupleCodec.decode/1

    cutoff Cordial.Wire.LengthFrame
    cutoff Cordial.Wire.NullFrame
    cutoff &Cordial.Wire.Buffer.feed/2

    # Delivery sanity law: confirms a subscriber genuinely receives both
    # {:attached, %Device{}} and {:detached, %Device{}} notifications.
    server_law monitor_delivers_attach_and_detach_events,
      servers: [
        monitor: {Monitor, @direct_monitor_opts}
      ],
      clients: [
        subscribers: {MonitorLawReachClient, nil}
      ],
      bound: [turns: 1, instances: 1],
      ensures:
        match?(
          [%{state: %{saw_attached?: true, saw_detached?: true}}],
          clients.subscribers
        ),
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """

    # Terminal closure delivery law: confirms an active subscriber receives
    # {tag, :closed} when the stream drops and subscriber monitors are cleared.
    server_law monitor_delivers_closed_event,
      servers: [
        monitor: {Monitor, @direct_monitor_opts}
      ],
      clients: [
        subscribers: {MonitorLawCloseReachClient, nil}
      ],
      bound: [turns: 1, instances: 1],
      ensures: closed_delivered?(clients.subscribers, servers.monitor),
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """

    # Bounded server_law (turns: 2, instances: 2): verifies :ensures no leaked
    # subscribers or monitors remain after subscribe, duplicate-subscribe,
    # unsubscribe, crash, attach/detach, and stream-close interleavings.
    server_law monitor_bounded_no_leaked_subscribers,
      servers: [
        monitor: {Monitor, @direct_monitor_opts}
      ],
      clients: [
        subscribers:
          {MonitorLawClient,
           [tag: :sub, event_step: :emit, allow_dup?: true, allow_drop?: true, allow_crash?: true]}
      ],
      bound: [turns: 2, instances: 2],
      history: {MonitorLawCollector, :starting},
      invariants: [monitor: consistent?(state, history)],
      ensures: no_leaks?(servers.monitor),
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """

    # Bounded multi-tag server_law (turns: 2, instances: 2): verifies scoping
    # by {caller_pid, tag} when one PID subscribes under multiple tags (:t1, :t2),
    # unsubscribes one tag, or crashes, leaving no leaked subscribers/monitors.
    server_law monitor_bounded_multi_tag_cleanup,
      servers: [
        monitor: {Monitor, @direct_monitor_opts}
      ],
      clients: [
        subscribers: {MonitorLawMultiTagClient, nil}
      ],
      bound: [turns: 2, instances: 2],
      history: {MonitorLawCollector, :starting},
      invariants: [monitor: consistent?(state, history)],
      ensures: no_leaks?(servers.monitor),
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """

    # Unbounded turns server_law (turns: :infinity, instances: 2) with
    # Lynx.Collector: verifies subscriber set & device registry stay consistent
    # with history at every step forever, no post-unsubscribe deliveries occur,
    # and no deadlocks or starvation occur.
    server_law monitor_unbounded_consistent_and_deadlock_free,
      servers: [
        monitor: {Monitor, @direct_monitor_opts}
      ],
      clients: [
        subscribers:
          {MonitorLawClient,
           [
             tag: :sub,
             event_step: :emit,
             allow_dup?: true,
             allow_drop?: false,
             allow_crash?: true
           ]}
      ],
      bound: [turns: :infinity, instances: 2],
      history: {MonitorLawCollector, :starting},
      invariants: [monitor: consistent?(state, history)],
      trust: :native,
      proof: ~LEAN"""
      monitor_check
      """
  end
end
