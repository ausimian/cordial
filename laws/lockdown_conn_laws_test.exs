defmodule Cordial.LockdownConnLawCollector do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Collector

  @impl Lynx.Collector
  def init(_arg) do
    %{
      expecting_tls_upgrade?: false,
      sent_during_tls_upgrade?: false
    }
  end

  @impl Lynx.Collector
  def collect(
        {:call, {:peer_send, _target, {:tuple_frame, %{"EnableSessionSSL" => true}}}, :ok, _from},
        history
      ) do
    %{history | expecting_tls_upgrade?: true}
  end

  def collect({:call, {:upgrade_tls, _id, _tls?, _creds}, _reply, _from}, history) do
    %{history | expecting_tls_upgrade?: false}
  end

  def collect({:call, {:close, _id, _tls?}, _reply, _from}, history) do
    %{history | expecting_tls_upgrade?: false}
  end

  def collect({:call, {:peer_close, _target}, _reply, _from}, history) do
    %{history | expecting_tls_upgrade?: false}
  end

  def collect({:info, {:DOWN, _ref, :process, _pid, _reason}, _sender}, history) do
    %{history | expecting_tls_upgrade?: false}
  end

  def collect({:call, {:send, _id, _tls?, _payload}, _reply, _from}, history) do
    if history.expecting_tls_upgrade? do
      %{history | sent_during_tls_upgrade?: true}
    else
      history
    end
  end

  def collect(_event, history) do
    history
  end
end

defmodule Cordial.LockdownConnFailureCollector do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Collector

  alias Cordial.Error

  @impl Lynx.Collector
  def init(_arg) do
    %{
      waiting: [],
      draining: nil,
      drained: 0,
      drained_tls_with_queue?: false,
      drained_disconnect_with_queue?: false
    }
  end

  @impl Lynx.Collector
  def collect({:noreply_call, {:request, _request, _timeout}, from}, history) do
    %{history | waiting: [from | history.waiting], draining: nil, drained: 0}
  end

  def collect({:continue, {:upgrade_tls, _pair_record}}, history) do
    draining = if match?([_, _ | _], history.waiting), do: :tls_failed, else: nil
    %{history | draining: draining, drained: 0}
  end

  def collect({:info, {:fake_transport, _id, _tls?, :closed}, _sender}, history) do
    draining = if match?([_, _ | _], history.waiting), do: :closed, else: nil
    %{history | draining: draining, drained: 0}
  end

  def collect({:reply, from, {:error, %Error{reason: reason}}}, history) do
    case remove_from(history.waiting, from) do
      {:ok, rest} ->
        if history.draining == reason do
          next_drained = history.drained + 1

          %{
            history
            | waiting: rest,
              drained: next_drained,
              drained_tls_with_queue?:
                history.drained_tls_with_queue? or
                  (reason == :tls_failed and next_drained >= 2),
              drained_disconnect_with_queue?:
                history.drained_disconnect_with_queue? or
                  (reason == :closed and next_drained >= 2)
          }
        else
          %{history | waiting: rest, draining: nil, drained: 0}
        end

      :error ->
        %{history | draining: nil, drained: 0}
    end
  end

  def collect({:reply, from, _reply}, history) do
    waiting =
      case remove_from(history.waiting, from) do
        {:ok, rest} -> rest
        :error -> history.waiting
      end

    %{history | waiting: waiting, draining: nil, drained: 0}
  end

  def collect(_event, history) do
    %{history | draining: nil, drained: 0}
  end

  defp remove_from([], _target), do: :error
  defp remove_from([target | rest], target), do: {:ok, rest}

  defp remove_from([other | rest], target) do
    case remove_from(rest, target) do
      {:ok, next_rest} -> {:ok, [other | next_rest]}
      :error -> :error
    end
  end
end

defmodule Cordial.LockdownConnLawCaller do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.Error
  alias Cordial.Server.LockdownConn

  @impl Lynx.Client
  def init(%{transport: transport, conn: conn}, mode) do
    _res = LockdownConn.connect(conn, transport, :infinity)
    %{conn: conn, mode: mode, step: 0, outcome: :none}
  end

  @impl Lynx.Client
  def turn(%{mode: :safety, step: 0} = state) do
    _res = LockdownConn.start_session(state.conn, "h1", "b1", :opaque_creds, :infinity)
    {:ok, %{state | step: 1}}
  end

  def turn(%{mode: :safety, step: 1} = state) do
    choices do
      :start_service ->
        _res = LockdownConn.start_service(state.conn, "svc", :infinity)
        {:ok, state}

      :stop_session ->
        _res = LockdownConn.stop_session(state.conn, :infinity)
        {:ok, state}

      :crash ->
        {:stop, :crashed, state}
    end
  end

  def turn(%{mode: :happy, step: 0} = state) do
    _res = LockdownConn.start_session(state.conn, "h1", "b1", :opaque_creds, :infinity)
    {:ok, %{state | step: 1}}
  end

  def turn(%{mode: :happy, step: 1} = state) do
    case LockdownConn.start_service(state.conn, "svc", :infinity) do
      {:ok, %{port: 62_078, ssl?: true}} ->
        {:stop, :normal, %{state | outcome: :service_ok}}

      _other ->
        {:stop, :normal, state}
    end
  end

  def turn(%{mode: :fail_path, step: 0} = state) do
    res = LockdownConn.start_session(state.conn, "h1", "b1", :opaque_creds, :infinity)

    case classify_outcome(res) do
      :none -> {:ok, %{state | step: 1}}
      failure -> {:stop, :normal, %{state | outcome: failure}}
    end
  end

  def turn(%{mode: :fail_path, step: 1} = state) do
    res = LockdownConn.start_service(state.conn, "svc", :infinity)
    {:stop, :normal, %{state | outcome: classify_outcome(res)}}
  end

  defp classify_outcome({:error, %Error{reason: :tls_failed}}), do: :tls_failed
  defp classify_outcome({:error, %Error{reason: :closed}}), do: :closed
  defp classify_outcome(_other), do: :none
end

defmodule Cordial.LockdownConnLawsTest do
  use ExUnit.Case, async: false
  use Lynx.Case

  @moduletag timeout: 300_000

  alias Cordial.{
    LockdownConnFailureCollector,
    LockdownConnLawCaller,
    LockdownConnLawCollector
  }

  alias Cordial.Server.LockdownConn
  alias Cordial.Test.{FakeDevicePeer, FakeTransport, TupleCodec}

  @start_session_request {:tuple_frame,
                          %{
                            "Label" => "cordial",
                            "ProtocolVersion" => "2",
                            "Request" => "StartSession",
                            "HostID" => "h1",
                            "SystemBUID" => "b1"
                          }}

  @lockdown_replies %{
    @start_session_request =>
      {:reply, {:tuple_frame, %{"SessionID" => "s1", "EnableSessionSSL" => true}}},
    {:tuple_frame,
     %{
       "Label" => "cordial",
       "ProtocolVersion" => "2",
       "Request" => "StartService",
       "Service" => "svc"
     }} => {:reply, {:tuple_frame, %{"Port" => 62_078, "EnableServiceSSL" => true}}},
    {:tuple_frame,
     %{
       "Label" => "cordial",
       "ProtocolVersion" => "2",
       "Request" => "StopSession",
       "SessionID" => "s1"
     }} => {:reply, {:tuple_frame, %{}}}
  }

  @disconnect_replies %{
    @start_session_request => :close
  }

  @conn_opts [
    transport: FakeTransport,
    codec: TupleCodec
  ]

  @doc false
  def conn_invariant?(state) do
    m = state.machine

    (m.phase != :session_active or m.session_id != nil) and
      (m.pending != nil or m.queue == []) and
      (m.phase != :upgrading_tls or match?({_from, :upgrading_tls}, m.pending))
  end

  @doc false
  def settled_cleanly?(servers) do
    match?(
      %{
        conn: [%{state: %{socket: nil, machine: %{pending: nil, queue: []}}}],
        transport: [%{state: %{connections: [], peer: :closed, pending_peer_recv: nil}}]
      },
      servers
    )
  end

  @doc false
  def any_caller_outcome?([], _target), do: false
  def any_caller_outcome?([%{state: %{outcome: target}} | _rest], target), do: true
  def any_caller_outcome?([_other | rest], target), do: any_caller_outcome?(rest, target)

  @doc false
  def all_callers_outcome?([%{state: %{outcome: target}}], target), do: true

  def all_callers_outcome?([%{state: %{outcome: target}} | rest], target),
    do: all_callers_outcome?(rest, target)

  def all_callers_outcome?(_other, _target), do: false

  @doc false
  def drained_with_queue?(servers, :tls_failed) do
    match?(%{conn: [%{history: %{drained_tls_with_queue?: true}}]}, servers)
  end

  def drained_with_queue?(servers, :closed) do
    match?(%{conn: [%{history: %{drained_disconnect_with_queue?: true}}]}, servers)
  end

  laws "Server.LockdownConn" do
    postlude "postlude/lockdown_conn"

    dynamic &FakeTransport.connect/1
    dynamic &FakeTransport.send/2
    dynamic &FakeTransport.recv/3
    dynamic &FakeTransport.setopts/2
    dynamic &FakeTransport.controlling_process/2
    dynamic &FakeTransport.upgrade_tls/2
    dynamic &FakeTransport.close/1
    dynamic &FakeTransport.handle_msg/2

    dynamic &TupleCodec.encode/1
    dynamic &TupleCodec.decode/1

    cutoff Cordial.Wire.MuxFrame
    cutoff Cordial.Wire.LengthFrame
    cutoff Cordial.Wire.NullFrame
    cutoff &Cordial.Wire.Buffer.feed/2

    # Reachability: happy path (StartSession -> TLS upgrade -> StartService succeeds).
    server_law lockdown_conn_reaches_start_service_happy_path,
      servers: [
        transport: {FakeTransport, []},
        conn: {LockdownConn, @conn_opts}
      ],
      clients: [
        peer:
          {FakeDevicePeer,
           [
             responder: {:map, @lockdown_replies},
             wait_for_send?: true,
             allow_reply?: true,
             allow_delay?: false,
             allow_tls_fail?: false,
             allow_drop?: false
           ]},
        callers: {LockdownConnLawCaller, :happy}
      ],
      bound: [turns: 2, instances: 2],
      reaches: any_caller_outcome?(clients.callers, :service_ok),
      trust: :native,
      proof: ~LEAN"""
      lockdown_conn_check
      """

    # Reachability: TLS failure drains a pending and queued caller cleanly with :tls_failed.
    server_law lockdown_conn_reaches_tls_failure_cleanup,
      servers: [
        transport: {FakeTransport, []},
        conn: {LockdownConn, @conn_opts}
      ],
      clients: [
        peer:
          {FakeDevicePeer,
           [
             responder: {:map, @lockdown_replies},
             wait_for_send?: true,
             allow_reply?: true,
             allow_delay?: false,
             allow_tls_fail?: true,
             allow_drop?: false
           ]},
        callers: {LockdownConnLawCaller, :fail_path}
      ],
      bound: [turns: 2, instances: 2],
      history: {LockdownConnFailureCollector, nil},
      reaches:
        drained_with_queue?(servers, :tls_failed) and
          all_callers_outcome?(clients.callers, :tls_failed) and
          settled_cleanly?(servers),
      trust: :native,
      proof: ~LEAN"""
      lockdown_conn_check
      """

    # Reachability: peer disconnect drains a pending and queued caller cleanly with :closed.
    server_law lockdown_conn_reaches_disconnect_cleanup,
      servers: [
        transport: {FakeTransport, []},
        conn: {LockdownConn, @conn_opts}
      ],
      clients: [
        peer:
          {FakeDevicePeer,
           [
             responder: {:map, @disconnect_replies},
             wait_for_send?: true,
             allow_reply?: true,
             allow_delay?: false,
             allow_tls_fail?: false,
             allow_drop?: false
           ]},
        callers: {LockdownConnLawCaller, :fail_path}
      ],
      bound: [turns: 2, instances: 2],
      history: {LockdownConnFailureCollector, nil},
      reaches:
        drained_with_queue?(servers, :closed) and
          all_callers_outcome?(clients.callers, :closed) and
          settled_cleanly?(servers),
      trust: :native,
      proof: ~LEAN"""
      lockdown_conn_check
      """

    # Bounded multi-turn server_law (turns: 2, instances: 1) with nondeterministic
    # FakeDevicePeer (reply, delay, TLS failure, disconnect):
    # exercises multi-step start_session -> TLS upgrade -> start_service / stop_session /
    # caller crash and fail_tls -> reply paths.
    # - :invariants: session_active => session_id != nil; pending == nil => queue == [];
    #   no send while phase == :upgrading_tls (verified on both conn state and transport wire)
    # - :ensures: no hung callers, no leaked connections/monitors, no server crashes
    server_law lockdown_conn_bounded_multi_turn_invariants_and_cleanup,
      servers: [
        transport: {FakeTransport, []},
        conn: {LockdownConn, @conn_opts}
      ],
      clients: [
        peer:
          {FakeDevicePeer,
           [
             responder: {:map, @lockdown_replies},
             allow_reply?: true,
             allow_delay?: true,
             allow_tls_fail?: true,
             allow_drop?: true
           ]},
        callers: {LockdownConnLawCaller, :safety}
      ],
      bound: [turns: 2, instances: 1],
      history: {LockdownConnLawCollector, nil},
      invariants: [
        conn: conn_invariant?(state),
        transport: not history.sent_during_tls_upgrade?
      ],
      ensures: settled_cleanly?(servers),
      trust: :native,
      proof: ~LEAN"""
      lockdown_conn_check
      """

    # Bounded concurrent server_law (turns: 1, instances: 2) with nondeterministic
    # FakeDevicePeer (reply, delay, TLS failure, disconnect):
    # exercises concurrent queued callers across TLS upgrade, delay, TLS failure, and drop.
    # - :invariants: session_active => session_id != nil; pending == nil => queue == [];
    #   no send while phase == :upgrading_tls (verified on both conn state and transport wire)
    # - :ensures: no hung callers, no leaked connections/monitors, no server crashes
    server_law lockdown_conn_bounded_concurrent_invariants_and_cleanup,
      servers: [
        transport: {FakeTransport, []},
        conn: {LockdownConn, @conn_opts}
      ],
      clients: [
        peer:
          {FakeDevicePeer,
           [
             responder: {:map, @lockdown_replies},
             allow_reply?: true,
             allow_delay?: true,
             allow_tls_fail?: true,
             allow_drop?: true
           ]},
        callers: {LockdownConnLawCaller, :safety}
      ],
      bound: [turns: 1, instances: 2],
      history: {LockdownConnLawCollector, nil},
      invariants: [
        conn: conn_invariant?(state),
        transport: not history.sent_during_tls_upgrade?
      ],
      ensures: settled_cleanly?(servers),
      trust: :native,
      proof: ~LEAN"""
      lockdown_conn_check
      """
  end
end
