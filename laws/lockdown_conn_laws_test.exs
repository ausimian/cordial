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

defmodule Cordial.LockdownConnCrashCollector do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Collector

  @impl Lynx.Collector
  def init(_arg) do
    %{
      waiting: [],
      killed_pending_pid: nil,
      killed_queued_pid: nil,
      killed_pending_replied?: false,
      killed_queued_replied?: false
    }
  end

  @impl Lynx.Collector
  def collect({:noreply_call, {:request, _request, _timeout}, from}, history) do
    %{history | waiting: append(history.waiting, from)}
  end

  def collect({:info, {:caller_killed, pid}, _sender}, history) do
    case history.waiting do
      [{^pid, _ref} | _rest] ->
        %{history | killed_pending_pid: pid}

      [_pending | queue] ->
        if pid_in_waiters?(queue, pid) do
          %{history | killed_queued_pid: pid}
        else
          history
        end

      [] ->
        history
    end
  end

  def collect({:reply, {pid, _ref} = from, _reply}, history) do
    waiting = remove_from(history.waiting, from)

    %{
      history
      | waiting: waiting,
        killed_pending_replied?:
          history.killed_pending_replied? or history.killed_pending_pid == pid,
        killed_queued_replied?: history.killed_queued_replied? or history.killed_queued_pid == pid
    }
  end

  def collect(_event, history) do
    history
  end

  defp append([], item), do: [item]
  defp append([head | rest], item), do: [head | append(rest, item)]

  defp pid_in_waiters?([], _pid), do: false
  defp pid_in_waiters?([{pid, _ref} | _rest], pid), do: true
  defp pid_in_waiters?([_other | rest], pid), do: pid_in_waiters?(rest, pid)

  defp remove_from([], _target), do: []
  defp remove_from([target | rest], target), do: rest
  defp remove_from([other | rest], target), do: [other | remove_from(rest, target)]
end

defmodule Cordial.LockdownConnCrashActor do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.Server.LockdownConn
  alias Cordial.Test.FakeTransport

  @impl Lynx.Client
  def init(%{transport: transport, conn: conn}, _arg) do
    _res = attach(conn, transport)
    %{conn: conn}
  end

  @impl Lynx.Client
  def turn(%{conn: conn} = state) do
    request =
      choices do
        :start_session -> :start_session
        :start_service -> :start_service
      end

    {caller_pid, mon_ref} =
      spawn_monitor(fn ->
        _res = run_request(conn, request)
        :ok
      end)

    Process.exit(caller_pid, :kill)

    receive do
      {:DOWN, ^mon_ref, :process, ^caller_pid, _exit_reason} -> :ok
    end

    {:stop, :normal, state}
  end

  defp run_request(conn, :start_session) do
    LockdownConn.start_session(conn, "h1", "b1", :opaque_creds, :infinity)
  end

  defp run_request(conn, :start_service) do
    LockdownConn.start_service(conn, "svc", :infinity)
  end

  # Mirrors Cordial.Lockdown: open a socket for the conn, then attach it.
  # connect_for/2 folds connect + controlling_process into one call to keep
  # the explored state space small. The transport runs with
  # `single_connection: true`, so a caller that loses the race returns once
  # the winner's socket is armed.
  defp attach(conn, transport) do
    case FakeTransport.connect_for(transport, conn) do
      {:ok, sock} ->
        LockdownConn.attach(conn, sock, :infinity)

      {:error, :already_connected} ->
        :ok

      {:error, _} = err ->
        err
    end
  end
end

defmodule Cordial.LockdownConnCrashReachActor do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.Server.LockdownConn
  alias Cordial.Test.FakeTransport

  @start_session_reply {:tuple_frame, %{"SessionID" => "s1", "EnableSessionSSL" => true}}
  @start_service_reply {:tuple_frame, %{"Port" => 62_078, "EnableServiceSSL" => true}}

  @impl Lynx.Client
  def init(%{transport: transport, conn: conn}, mode) do
    :ok = FakeTransport.attach_peer(transport)
    :ok = attach(conn, transport)
    %{transport: transport, conn: conn, mode: mode, outcome: :none}
  end

  @impl Lynx.Client
  def turn(%{transport: transport, conn: conn, mode: :pending} = state) do
    parent = self()

    {doomed_pid, doomed_mon} =
      spawn_monitor(fn ->
        _res = LockdownConn.start_session(conn, "h1", "b1", :opaque_creds, :infinity)
        :ok
      end)

    {:ok, sock, _frame} = FakeTransport.peer_recv_socket(transport, :infinity)

    Process.exit(doomed_pid, :kill)

    reason =
      receive do
        {:DOWN, ^doomed_mon, :process, ^doomed_pid, exit_reason} -> exit_reason
      end

    if reason == :killed do
      Kernel.send(conn, {:caller_killed, doomed_pid})
    end

    {survivor_pid, survivor_mon} =
      spawn_monitor(fn ->
        res = LockdownConn.start_service(conn, "svc", :infinity)
        Kernel.send(parent, {:survivor_res, res})
        :ok
      end)

    :ok = FakeTransport.peer_send(sock, @start_session_reply)

    {:ok, tls_sock, _service_frame} = FakeTransport.peer_recv_socket(transport, :infinity)
    :ok = FakeTransport.peer_send(tls_sock, @start_service_reply)

    outcome =
      receive do
        {:survivor_res, {:ok, %{port: 62_078, ssl?: true}}} -> :service_ok
        {:survivor_res, _other} -> :none
      end

    receive do
      {:DOWN, ^survivor_mon, :process, ^survivor_pid, _reason} -> :ok
    end

    {:stop, :normal, %{state | outcome: outcome}}
  end

  def turn(%{transport: transport, conn: conn, mode: :queued} = state) do
    parent = self()

    {first_pid, first_mon} =
      spawn_monitor(fn ->
        _res = LockdownConn.start_session(conn, "h1", "b1", :opaque_creds, :infinity)
        :ok
      end)

    {:ok, sock, _frame} = FakeTransport.peer_recv_socket(transport, :infinity)

    {killer_pid, killer_mon} =
      spawn_monitor(fn ->
        receive do
          {:kill, doomed_pid} ->
            mon_ref = Process.monitor(doomed_pid)
            Process.exit(doomed_pid, :kill)

            reason =
              receive do
                {:DOWN, ^mon_ref, :process, ^doomed_pid, exit_reason} -> exit_reason
              end

            if reason == :killed do
              Kernel.send(conn, {:caller_killed, doomed_pid})
            end

            :ok
        end
      end)

    doomed_pid =
      spawn(fn ->
        _res = LockdownConn.start_service(conn, "svc", :infinity)
        :ok
      end)

    Kernel.send(killer_pid, {:kill, doomed_pid})

    receive do
      {:DOWN, ^killer_mon, :process, ^killer_pid, _reason} -> :ok
    end

    :ok = FakeTransport.peer_send(sock, @start_session_reply)

    receive do
      {:DOWN, ^first_mon, :process, ^first_pid, _reason} -> :ok
    end

    {:ok, tls_sock, _dead_service_frame} = FakeTransport.peer_recv_socket(transport, :infinity)
    :ok = FakeTransport.peer_send(tls_sock, @start_service_reply)

    {survivor_pid, survivor_mon} =
      spawn_monitor(fn ->
        res = LockdownConn.start_service(conn, "svc", :infinity)
        Kernel.send(parent, {:survivor_res, res})
        :ok
      end)

    {:ok, tls_sock2, _survivor_service_frame} =
      FakeTransport.peer_recv_socket(transport, :infinity)

    :ok = FakeTransport.peer_send(tls_sock2, @start_service_reply)

    outcome =
      receive do
        {:survivor_res, {:ok, %{port: 62_078, ssl?: true}}} -> :service_ok
        {:survivor_res, _other} -> :none
      end

    receive do
      {:DOWN, ^survivor_mon, :process, ^survivor_pid, _reason} -> :ok
    end

    {:stop, :normal, %{state | outcome: outcome}}
  end

  # Mirrors Cordial.Lockdown: open a socket for the conn, then attach it.
  # connect_for/2 folds connect + controlling_process into one call to keep
  # the explored state space small. The transport runs with
  # `single_connection: true`, so a caller that loses the race returns once
  # the winner's socket is armed.
  defp attach(conn, transport) do
    case FakeTransport.connect_for(transport, conn) do
      {:ok, sock} ->
        LockdownConn.attach(conn, sock, :infinity)

      {:error, :already_connected} ->
        :ok

      {:error, _} = err ->
        err
    end
  end
end

defmodule Cordial.LockdownConnLawCaller do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.Error
  alias Cordial.Server.LockdownConn
  alias Cordial.Test.FakeTransport

  @impl Lynx.Client
  def init(%{transport: transport, conn: conn}, mode) do
    opened? = attach(conn, transport) == :ok
    %{conn: conn, mode: mode, step: 0, outcome: :none, opened?: opened?}
  end

  # Like Cordial.Lockdown.open/2, a failed open leaves the caller with no
  # conn to use; for a crash survivor that is a valid outcome.
  @impl Lynx.Client
  def turn(%{opened?: false, mode: :crash_survivor} = state) do
    {:stop, :normal, %{state | outcome: :valid}}
  end

  def turn(%{opened?: false} = state) do
    {:stop, :normal, state}
  end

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

  def turn(%{mode: :crash_survivor, step: 0} = state) do
    case LockdownConn.start_session(state.conn, "h1", "b1", :opaque_creds, :infinity) do
      :ok ->
        {:ok, %{state | step: 1, outcome: :valid}}

      {:error, %Error{reason: :invalid_state, detail: :session_active}} ->
        {:ok, %{state | step: 1, outcome: :valid}}

      {:error, %Error{reason: reason}} when reason in [:closed, :tls_failed] ->
        {:stop, :normal, %{state | outcome: :valid}}

      _other ->
        {:stop, :normal, %{state | outcome: :invalid}}
    end
  end

  def turn(%{mode: :crash_survivor, step: 1} = state) do
    outcome =
      case LockdownConn.start_service(state.conn, "svc", :infinity) do
        {:ok, %{port: 62_078, ssl?: true}} ->
          :valid

        {:error, %Error{reason: :closed}} ->
          :valid

        _other ->
          :invalid
      end

    {:stop, :normal, %{state | outcome: outcome}}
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
  # Mirrors Cordial.Lockdown: open a socket for the conn, then attach it.
  # connect_for/2 folds connect + controlling_process into one call to keep
  # the explored state space small. The transport runs with
  # `single_connection: true`, so a caller that loses the race returns once
  # the winner's socket is armed.
  defp attach(conn, transport) do
    case FakeTransport.connect_for(transport, conn) do
      {:ok, sock} ->
        LockdownConn.attach(conn, sock, :infinity)

      {:error, :already_connected} ->
        :ok

      {:error, _} = err ->
        err
    end
  end
end

# Model the remaining allowance at dispatch independently of wall time.
# Only the second request has time to write, and its send times out.
defmodule Cordial.LockdownConnLawTimer do
  @moduledoc false
  use Lynx.Recorder

  def arm(_from, timeout), do: {:ok, timeout}
  def remaining([{_, timeout}], _pending), do: timeout - 1
end

defmodule Cordial.LockdownConnTimeoutTransport do
  @moduledoc false
  use Lynx.Recorder

  def setopts(:sock, _opts), do: :ok
  def send(:sock, _frame, 1), do: {:error, :timeout}
  def send(:sock, _frame, _other), do: {:error, :unexpected_budget}
  def close(:sock), do: :ok
end

defmodule Cordial.LockdownConnDeadlineClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Cordial.Error
  alias Cordial.Server.LockdownConn

  @impl Lynx.Client
  def init(%{conn: conn}, _arg), do: conn

  @impl Lynx.Client
  def turn(conn) do
    :ok = LockdownConn.attach(conn, :sock, :infinity)

    {:error, %Error{reason: :timeout}} =
      GenServer.call(conn, {:request, :query_type, 1}, :infinity)

    {:ok, :connected} = LockdownConn.phase(conn, :infinity)

    {:error, %Error{reason: :timeout}} =
      GenServer.call(conn, {:request, :query_type, 2}, :infinity)

    {:ok, :closed} = LockdownConn.phase(conn, :infinity)
    {:stop, :normal, :checked}
  end
end

defmodule Cordial.LockdownConnLawsTest do
  use ExUnit.Case, async: false
  use Lynx.Case

  @moduletag timeout: 300_000

  alias Cordial.{
    LockdownConnCrashActor,
    LockdownConnCrashCollector,
    LockdownConnCrashReachActor,
    LockdownConnDeadlineClient,
    LockdownConnFailureCollector,
    LockdownConnLawTimer,
    LockdownConnTimeoutTransport,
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
        conn: [%{state: %{socket: nil, timers: [], machine: %{pending: nil, queue: []}}}],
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

  @doc false
  def killed_caller_replied?(servers, :pending) do
    match?(%{conn: [%{history: %{killed_pending_replied?: true}}]}, servers)
  end

  def killed_caller_replied?(servers, :queued) do
    match?(%{conn: [%{history: %{killed_queued_replied?: true}}]}, servers)
  end

  laws "Server.LockdownConn" do
    postlude "postlude/lockdown_conn"

    dynamic &FakeTransport.connect/2
    dynamic &FakeTransport.send/3
    dynamic &FakeTransport.recv/3
    dynamic &FakeTransport.setopts/2
    dynamic &FakeTransport.controlling_process/2
    dynamic &FakeTransport.upgrade_tls/3
    dynamic &FakeTransport.close/1
    dynamic &FakeTransport.handle_msg/2

    dynamic &TupleCodec.new/1
    dynamic &TupleCodec.encode/1
    dynamic &TupleCodec.decode/2
    dynamic &TupleCodec.buffered?/1

    dynamic &LockdownConnLawTimer.arm/2
    dynamic &LockdownConnLawTimer.remaining/2
    dynamic &LockdownConnTimeoutTransport.setopts/2
    dynamic &LockdownConnTimeoutTransport.send/3
    dynamic &LockdownConnTimeoutTransport.close/1

    cutoff &Cordial.Server.RequestTimer.deadline/1
    cutoff Cordial.Wire.MuxFrame
    cutoff Cordial.Wire.LengthFrame
    cutoff Cordial.Wire.NullFrame
    cutoff &Cordial.Wire.Buffer.feed/2

    server_law lockdown_conn_expires_unsent_then_closes_on_send_timeout,
      servers: [
        conn:
          {LockdownConn,
           [
             transport: LockdownConnTimeoutTransport,
             codec: TupleCodec,
             timer: LockdownConnLawTimer
           ]}
      ],
      clients: [caller: {LockdownConnDeadlineClient, nil}],
      bound: [turns: 1, instances: 1],
      invariants: [conn: conn_invariant?(state)],
      reaches:
        match?([%{state: :checked}], clients.caller) and
          match?(
            [%{state: %{socket: nil, timers: [], machine: %{pending: nil, queue: []}}}],
            servers.conn
          ),
      trust: :native,
      proof: ~LEAN"""
      lockdown_conn_check
      """

    # Reachability: happy path (StartSession -> TLS upgrade -> StartService succeeds).
    server_law lockdown_conn_reaches_start_service_happy_path,
      servers: [
        transport: {FakeTransport, [single_connection: true]},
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
        transport: {FakeTransport, [single_connection: true]},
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
        transport: {FakeTransport, [single_connection: true]},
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
    # exercises multi-step start_session -> TLS upgrade -> start_service / stop_session
    # and fail_tls -> reply paths.
    # - :invariants: session_active => session_id != nil; pending == nil => queue == [];
    #   no send while phase == :upgrading_tls (verified on both conn state and transport wire)
    # - :ensures: no hung callers, no leaked connections/monitors, no server crashes
    server_law lockdown_conn_bounded_multi_turn_invariants_and_cleanup,
      servers: [
        transport: {FakeTransport, [single_connection: true]},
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
        transport: {FakeTransport, [single_connection: true]},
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

    # Reachability: a caller killed while its StartSession request is pending does
    # not wedge or crash LockdownConn, and a surviving caller still receives its
    # StartService reply over the upgraded TLS connection.
    server_law lockdown_conn_reaches_mid_call_pending_crash_recovery,
      servers: [
        transport: {FakeTransport, [single_connection: true]},
        conn: {LockdownConn, @conn_opts}
      ],
      clients: [
        actor: {LockdownConnCrashReachActor, :pending}
      ],
      bound: [turns: 1, instances: 1],
      history: {LockdownConnCrashCollector, nil},
      reaches:
        killed_caller_replied?(servers, :pending) and
          any_caller_outcome?(clients.actor, :service_ok) and
          settled_cleanly?(servers),
      trust: :native,
      proof: ~LEAN"""
      lockdown_conn_check
      """

    # Reachability: a caller killed while its StartService request is queued behind
    # an active StartSession is drained cleanly without crashing LockdownConn, and
    # a surviving caller still completes StartService afterwards.
    server_law lockdown_conn_reaches_mid_call_queued_crash_recovery,
      servers: [
        transport: {FakeTransport, [single_connection: true]},
        conn: {LockdownConn, @conn_opts}
      ],
      clients: [
        actor: {LockdownConnCrashReachActor, :queued}
      ],
      bound: [turns: 1, instances: 1],
      history: {LockdownConnCrashCollector, nil},
      reaches:
        killed_caller_replied?(servers, :queued) and
          any_caller_outcome?(clients.actor, :service_ok) and
          settled_cleanly?(servers),
      trust: :native,
      proof: ~LEAN"""
      lockdown_conn_check
      """

    # Bounded mid-call caller crash server_law (turns: 2, instances: 1) with
    # nondeterministic FakeDevicePeer (reply, delay, TLS failure, disconnect):
    # a second actor terminates a concurrent caller mid-call (while pending or
    # queued) while a surviving caller exercises start_session -> start_service.
    # - :invariants: session_active => session_id != nil; pending == nil => queue == [];
    #   no send while phase == :upgrading_tls (verified on both conn state and transport wire)
    # - :ensures: surviving caller receives valid replies, no hung callers, no leaked
    #   connections/monitors, no server crashes
    server_law lockdown_conn_bounded_mid_call_caller_crash_invariants_and_cleanup,
      servers: [
        transport: {FakeTransport, [single_connection: true]},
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
        crash_actor: {LockdownConnCrashActor, nil},
        survivor: {LockdownConnLawCaller, :crash_survivor}
      ],
      bound: [turns: 2, instances: 1],
      history: {LockdownConnLawCollector, nil},
      invariants: [
        conn: conn_invariant?(state),
        transport: not history.sent_during_tls_upgrade?
      ],
      ensures: all_callers_outcome?(clients.survivor, :valid) and settled_cleanly?(servers),
      trust: :native,
      proof: ~LEAN"""
      lockdown_conn_check
      """
  end
end
