defmodule Cordial.Monitor.CoordinatorTest do
  use ExUnit.Case, async: true

  import ExUnit.CaptureLog

  alias Cordial.Codec.Mux
  alias Cordial.{Device, Error, Monitor}
  alias Cordial.Monitor.Supervisor, as: MonitorSupervisor
  alias Cordial.Test.{FakeTransport, ManualTimer, Sync, TupleCodec}

  defp result_frame(code) do
    {:tuple_frame, %{tag: 1, payload: %{"MessageType" => "Result", "Number" => code}}}
  end

  defp attached_frame(id, udid, conn_type \\ "USB") do
    {:tuple_frame,
     %{
       tag: 0,
       payload: %{
         "MessageType" => "Attached",
         "DeviceID" => id,
         "Properties" => %{
           "SerialNumber" => udid,
           "ConnectionType" => conn_type
         }
       }
     }}
  end

  defp detached_frame(id) do
    {:tuple_frame, %{tag: 0, payload: %{"MessageType" => "Detached", "DeviceID" => id}}}
  end

  defp accept_listen(ep, initial_frames \\ []) do
    {:ok, sock, {:tuple_frame, %{tag: 1, payload: %{"MessageType" => "Listen"}}}} =
      FakeTransport.peer_recv_any(ep, 5_000)

    :ok = FakeTransport.peer_send(sock, result_frame(0))
    Enum.each(initial_frames, fn frame -> :ok = FakeTransport.peer_send(sock, frame) end)
    sock
  end

  defp active_socket_count(ep) do
    length(:sys.get_state(ep).connections)
  end

  defp worker_supervisor_pid(sup) do
    sup
    |> Supervisor.which_children()
    |> Enum.find_value(fn
      {Cordial.Monitor.WorkerSupervisor, pid, :supervisor, _} -> pid
      _ -> nil
    end)
  end

  defp current_worker_pids(sup) do
    sup
    |> worker_supervisor_pid()
    |> DynamicSupervisor.which_children()
    |> Enum.map(&elem(&1, 1))
  end

  defp ets_tables_owned_by(pid) do
    Enum.filter(:ets.all(), fn tid -> :ets.info(tid, :owner) == pid end)
  end

  defp unique_name(prefix) do
    :"cordial_coord_#{prefix}_#{System.unique_integer([:positive])}"
  end

  defp start_reconnecting_monitor(opts) do
    name = Keyword.get_lazy(opts, :name, fn -> unique_name("mon") end)
    ep = Keyword.fetch!(opts, :endpoint)
    {timer, opts} = Keyword.pop(opts, :timer)
    {random, opts} = Keyword.pop(opts, :random)

    public_opts =
      opts
      |> Keyword.put(:name, name)
      |> Keyword.put_new(:transport, FakeTransport)
      |> Keyword.put_new(:codec, TupleCodec)
      |> Keyword.put(:endpoint, ep)

    seam_opts =
      []
      |> maybe_put_seam(:timer, if(timer, do: {ManualTimer, timer}, else: nil))
      |> maybe_put_seam(:random, random)

    sup =
      start_supervised!(%{
        id: {:test_mon_sup, name},
        start: {MonitorSupervisor, :start_link_with_seams, [public_opts, seam_opts]},
        type: :supervisor,
        restart: :temporary
      })

    {sup, name}
  end

  defp maybe_put_seam(opts, _key, nil), do: opts
  defp maybe_put_seam(opts, key, val), do: Keyword.put(opts, key, val)

  defp has_local_fun?(fun) when is_function(fun) do
    :erlang.fun_info(fun, :type) == {:type, :local}
  end

  defp has_local_fun?(%_{} = struct), do: struct |> Map.from_struct() |> has_local_fun?()

  defp has_local_fun?(map) when is_map(map) do
    Enum.any?(map, fn {k, v} -> has_local_fun?(k) or has_local_fun?(v) end)
  end

  defp has_local_fun?(tuple) when is_tuple(tuple) do
    tuple |> Tuple.to_list() |> has_local_fun?()
  end

  defp has_local_fun?(list) when is_list(list) do
    Enum.any?(list, &has_local_fun?/1)
  end

  defp has_local_fun?(_term), do: false

  # Custom transport recording close/1 calls and optionally raising on close/1
  defmodule RecordingCloseTransport do
    @behaviour Cordial.Transport

    @impl true
    def connect({owner, opts}, _timeout), do: {:ok, {owner, opts}}

    @impl true
    def send(_sock, _payload, _timeout), do: :ok

    @impl true
    def recv(_sock, 0, _timeout) do
      {:ok, {:tuple_frame, %{tag: 1, payload: %{"MessageType" => "Result", "Number" => 0}}}}
    end

    @impl true
    def setopts(_sock, _opts), do: :ok

    @impl true
    def controlling_process(_sock, _pid), do: :ok

    @impl true
    def upgrade_tls(_sock, _creds, _timeout), do: {:error, :unsupported}

    @impl true
    def close({owner, opts}) do
      send(owner, :transport_closed)
      if Keyword.get(opts, :raise_on_close?, false), do: raise("close boom")
      :ok
    end

    @impl true
    def handle_msg(_msg, _sock), do: :ignore
  end

  # Custom transport that drops immediately after arming active: :once (closing
  # between handle_continue's {:connected} and Coordinator's subscribe/3 call).
  defmodule DropBeforeSubscribeTransport do
    @behaviour Cordial.Transport

    @impl true
    def connect(agent, _timeout) do
      attempt = Agent.get_and_update(agent, fn n -> {n, n + 1} end)
      {:ok, {:drop_sock, attempt}}
    end

    @impl true
    def send(_sock, _payload, _timeout), do: :ok

    @impl true
    def recv(_sock, 0, _timeout) do
      {:ok, {:tuple_frame, %{tag: 1, payload: %{"MessageType" => "Result", "Number" => 0}}}}
    end

    @impl true
    def setopts({:drop_sock, 0}, active: :once) do
      # Immediately deliver :closed to Server.Monitor's mailbox so it closes
      # before Coordinator's subscribe/3 call is processed.
      Kernel.send(self(), {:drop_transport, {:drop_sock, 0}, :closed})
      :ok
    end

    def setopts(_sock, _opts), do: :ok

    @impl true
    def controlling_process(_sock, _pid), do: :ok

    @impl true
    def upgrade_tls(_sock, _creds, _timeout), do: {:error, :unsupported}

    @impl true
    def close(_sock), do: :ok

    @impl true
    def handle_msg({:drop_transport, sock, :closed}, sock), do: :closed
    def handle_msg(_msg, _sock), do: :ignore
  end

  describe "supervision topology, hot-code-upgrade safety, and single-socket invariant" do
    test "supervises WorkerSupervisor (hosting Server.Monitor) and Coordinator without local funs in state" do
      {:ok, ep} = FakeTransport.start_link()
      {:ok, timer} = ManualTimer.start_link(notify: self())

      peer = Task.async(fn -> accept_listen(ep) end)

      # Omit :random so Coordinator uses its default (hot-code-upgrade safe) state
      {sup, name} =
        start_reconnecting_monitor(
          endpoint: ep,
          timer: timer,
          reconnect: [initial_delay: 100, max_delay: 1_000, jitter: 0.25]
        )

      sock = Task.await(peer, 5_000)

      # H1: default Coordinator state must hold zero local funs
      coord_state = :sys.get_state(Process.whereis(name))
      refute has_local_fun?(coord_state)

      children = Supervisor.which_children(sup)
      ids = children |> Enum.map(&elem(&1, 0)) |> Enum.sort()
      assert ids == [Cordial.Monitor.Coordinator, Cordial.Monitor.WorkerSupervisor]
      assert length(children) == 2
      assert length(current_worker_pids(sup)) == 1
      assert active_socket_count(ep) == 1

      # Drop stream and verify default random path stays within downward jitter range [75, 100]
      :ok = FakeTransport.peer_close(sock)
      assert_receive {:timer_scheduled, _ref, delay}, 5_000
      assert delay >= 75 and delay <= 100
      assert current_worker_pids(sup) == []
      assert active_socket_count(ep) == 0

      # Trigger reconnect
      {:ok, ^delay} = ManualTimer.fire_next(timer)
      sock2 = accept_listen(ep)

      Sync.wait_until(fn ->
        match?({:ok, []}, Monitor.devices(name))
      end)

      assert length(Supervisor.which_children(sup)) == 2
      assert length(current_worker_pids(sup)) == 1
      assert active_socket_count(ep) == 1
      _ = sock2
    end

    test "returns {:error, {:already_started, pid}} on duplicate :name without leaking a supervisor or socket" do
      {:ok, ep} = FakeTransport.start_link()
      {:ok, timer} = ManualTimer.start_link(notify: self())
      name = unique_name("dup")

      peer1 = Task.async(fn -> accept_listen(ep) end)

      {_sup, ^name} =
        start_reconnecting_monitor(
          name: name,
          endpoint: ep,
          timer: timer,
          reconnect: [initial_delay: 100, max_delay: 1_000, jitter: 0.0]
        )

      _sock1 = Task.await(peer1, 5_000)
      existing_pid = Process.whereis(name)
      assert is_pid(existing_pid)
      assert active_socket_count(ep) == 1

      # Second start with the same :name must fail immediately with
      # {:error, {:already_started, existing_pid}} BEFORE opening any socket.
      assert {:error, {:already_started, ^existing_pid}} =
               MonitorSupervisor.start_link(
                 name: name,
                 transport: FakeTransport,
                 codec: TupleCodec,
                 endpoint: ep,
                 reconnect: [initial_delay: 100, max_delay: 1_000, jitter: 0.0]
               )

      assert active_socket_count(ep) == 1
      assert Process.whereis(name) == existing_pid
    end

    test "init/1 is idempotent under supervisor code_change/3" do
      {:ok, ep} = FakeTransport.start_link()
      {:ok, timer} = ManualTimer.start_link(notify: self())
      name = unique_name("code_change")

      parent_sup =
        start_supervised!(%{
          id: {:parent_sup, name},
          start: {Supervisor, :start_link, [[], [strategy: :one_for_one]]},
          type: :supervisor
        })

      peer = Task.async(fn -> accept_listen(ep, [attached_frame(1, "UDID-CC-1")]) end)

      public_opts = [
        name: name,
        transport: FakeTransport,
        codec: TupleCodec,
        endpoint: ep,
        reconnect: [initial_delay: 80, max_delay: 400, jitter: 0.0]
      ]

      child_spec = %{
        id: name,
        start:
          {MonitorSupervisor, :start_link_with_seams,
           [public_opts, [timer: {ManualTimer, timer}]]},
        type: :supervisor,
        restart: :permanent,
        shutdown: :infinity
      }

      {:ok, sup} = Supervisor.start_child(parent_sup, child_spec)
      sock1 = Task.await(peer, 5_000)

      Sync.wait_until(fn ->
        match?({:ok, [%Device{id: 1, udid: "UDID-CC-1"}]}, Monitor.devices(name))
      end)

      [table] = ets_tables_owned_by(sup)
      worker_sup = worker_supervisor_pid(sup)
      [worker] = current_worker_pids(sup)

      log =
        capture_log(fn ->
          assert :ok = :sys.suspend(sup)
          assert :ok = :sys.change_code(sup, MonitorSupervisor, :old_vsn, [])
          assert :ok = :sys.resume(sup)
          # Synchronize with parent_sup so any stray {ref, tid} message would be logged.
          _ = Supervisor.which_children(parent_sup)
        end)

      refute log =~ "unexpected message"
      assert ets_tables_owned_by(sup) == [table]
      assert worker_supervisor_pid(sup) == worker_sup
      assert current_worker_pids(sup) == [worker]
      assert {:ok, [%Device{id: 1, udid: "UDID-CC-1"}]} = Monitor.devices(name)

      # Reconnect still works through the original :via ETS table after code_change/3.
      :ok = FakeTransport.peer_close(sock1)
      assert_receive {:timer_scheduled, _, 80}, 5_000
      {:ok, 80} = ManualTimer.fire_next(timer)
      _sock2 = accept_listen(ep, [attached_frame(2, "UDID-CC-2")])

      Sync.wait_until(fn ->
        match?({:ok, [%Device{id: 2, udid: "UDID-CC-2"}]}, Monitor.devices(name))
      end)

      assert ets_tables_owned_by(sup) == [table]
    end

    test "code_change/3 does not resend {ref, tid} to a non-supervisor starter" do
      {:ok, ep} = FakeTransport.start_link()
      name = unique_name("code_change_owner")
      peer = Task.async(fn -> accept_listen(ep) end)

      {:ok, sup} =
        MonitorSupervisor.start_link(
          name: name,
          transport: FakeTransport,
          codec: TupleCodec,
          endpoint: ep,
          reconnect: [initial_delay: 80, max_delay: 400, jitter: 0.0]
        )

      on_exit(fn ->
        try do
          if Process.alive?(sup), do: Supervisor.stop(sup, :normal, 5_000)
        catch
          :exit, _ -> :ok
        end
      end)

      _sock = Task.await(peer, 5_000)
      [table] = ets_tables_owned_by(sup)

      assert :ok = :sys.suspend(sup)
      assert :ok = :sys.change_code(sup, MonitorSupervisor, :old_vsn, [])
      assert :ok = :sys.resume(sup)

      assert ets_tables_owned_by(sup) == [table]
      {:messages, messages} = Process.info(self(), :messages)
      refute Enum.any?(messages, &match?({ref, _} when is_reference(ref), &1))
      assert {:ok, []} = Monitor.devices(name)
    end
  end

  describe "backoff progression, cap, downward jitter, reset, and repeated outages" do
    test "progresses exponentially, caps at max_delay, applies downward jitter, and resets on reconnect" do
      {:ok, ep} = FakeTransport.start_link()
      {:ok, timer} = ManualTimer.start_link(notify: self())

      {:ok, samples} = Agent.start_link(fn -> [1_000, 0, 500, 1_000, 1_000] end)

      random_fn = fn ->
        Agent.get_and_update(samples, fn
          [h | t] -> {h, t}
          [] -> {1_000, []}
        end)
      end

      peer = Task.async(fn -> accept_listen(ep) end)

      {_sup, name} =
        start_reconnecting_monitor(
          endpoint: ep,
          timer: timer,
          random: random_fn,
          reconnect: [initial_delay: 100, max_delay: 300, jitter: 0.5]
        )

      sock1 = Task.await(peer, 5_000)
      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(name, tag)

      :ok = FakeTransport.set_connect_result(ep, {:error, :econnrefused})
      :ok = FakeTransport.peer_close(sock1)

      # Attempt 0: base=100, jitter=50%, sample=1000 -> delay=100
      assert_receive {^tag, {:disconnected, %Error{reason: :closed}}}, 5_000
      assert_receive {:timer_scheduled, _r1, 100}, 5_000
      assert active_socket_count(ep) == 0

      # Attempt 1 fails (:econnrefused): base=200, spread=100, sample=0 -> delay=100
      {:ok, 100} = ManualTimer.fire_next(timer)
      assert_receive {:timer_scheduled, _r2, 100}, 5_000
      refute_receive {^tag, {:disconnected, _}}, 50

      # Attempt 2 fails (:timeout is retryable too!): base=300 (capped), spread=150, sample=500 -> delay=225
      :ok = FakeTransport.set_connect_result(ep, {:error, :timeout})
      {:ok, 100} = ManualTimer.fire_next(timer)
      assert_receive {:timer_scheduled, _r3, 225}, 5_000

      assert {:error, %Error{reason: :disconnected, detail: %Error{reason: :timeout}}} =
               Monitor.devices(name)

      refute_receive {^tag, {:disconnected, _}}, 50

      # Attempt 3 fails: base=300 (capped), spread=150, sample=1000 -> delay=300
      {:ok, 225} = ManualTimer.fire_next(timer)
      assert_receive {:timer_scheduled, _r4, 300}, 5_000

      # Now allow endpoint to recover on Attempt 4
      :ok = FakeTransport.set_connect_result(ep, :ok)
      {:ok, 300} = ManualTimer.fire_next(timer)
      sock2 = accept_listen(ep)

      assert_receive {^tag, :reconnected}, 5_000
      assert {:ok, []} = Monitor.devices(name)
      assert active_socket_count(ep) == 1

      # Second outage proves backoff reset to initial_delay (100, sample=1000 -> 100)
      :ok = FakeTransport.peer_close(sock2)
      assert_receive {^tag, {:disconnected, %Error{reason: :closed}}}, 5_000
      assert_receive {:timer_scheduled, _r5, 100}, 5_000
      assert ManualTimer.history(timer) == [100, 100, 225, 300, 100]
    end

    test "retries cleanly when stream drops between {:connected} and Coordinator subscribe/3" do
      {:ok, attempt_agent} = Agent.start_link(fn -> 0 end)
      {:ok, timer} = ManualTimer.start_link(notify: self())

      {_sup, name} =
        start_reconnecting_monitor(
          transport: DropBeforeSubscribeTransport,
          endpoint: attempt_agent,
          timer: timer,
          random: fn -> 1_000 end,
          reconnect: [initial_delay: 40, max_delay: 200, jitter: 0.0, retry_initial?: true]
        )

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(name, tag)
      assert_receive {^tag, {:disconnected, %Error{}}}, 5_000

      # Attempt 0 connects, arms active: :once, drops before subscribe/3 -> schedules retry (40ms)
      assert_receive {:timer_scheduled, _r1, 40}, 5_000
      refute_receive {^tag, :reconnected}, 50

      # Attempt 1 connects and stays open -> :reconnected!
      {:ok, 40} = ManualTimer.fire_next(timer)
      assert_receive {^tag, :reconnected}, 5_000
      assert {:ok, []} = Monitor.devices(name)
    end
  end

  describe "max_attempts exhaustion, non-retryable errors, stop_on_close?, and recovery" do
    test "exhausts finite max_attempts with :reconnect_exhausted, logs error, stops, and recovers via parent restart" do
      {:ok, ep} = FakeTransport.start_link()
      {:ok, timer} = ManualTimer.start_link(notify: self())
      name = unique_name("exhaust")

      parent_sup =
        start_supervised!(%{
          id: {:parent_sup, name},
          start: {Supervisor, :start_link, [[], [strategy: :one_for_one]]},
          type: :supervisor
        })

      peer = Task.async(fn -> accept_listen(ep) end)

      public_opts = [
        name: name,
        transport: FakeTransport,
        codec: TupleCodec,
        endpoint: ep,
        stop_on_close?: true,
        reconnect: [initial_delay: 50, max_delay: 500, jitter: 0.0, max_attempts: 2]
      ]

      child_spec = %{
        id: name,
        start:
          {MonitorSupervisor, :start_link_with_seams,
           [public_opts, [timer: {ManualTimer, timer}, random: fn -> 1_000 end]]},
        type: :supervisor,
        restart: :permanent,
        shutdown: :infinity
      }

      {:ok, _mon_sup} = Supervisor.start_child(parent_sup, child_spec)
      sock = Task.await(peer, 5_000)
      coord_pid = Process.whereis(name)
      coord_mon = Process.monitor(coord_pid)

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(name, tag)

      :ok = FakeTransport.set_connect_result(ep, {:error, :econnrefused})
      :ok = FakeTransport.peer_close(sock)

      assert_receive {^tag, {:disconnected, %Error{reason: :closed}}}, 5_000
      assert_receive {:timer_scheduled, _, 50}, 5_000

      {:ok, 50} = ManualTimer.fire_next(timer)
      assert_receive {:timer_scheduled, _, 100}, 5_000

      expected_err = %Error{
        reason: :reconnect_exhausted,
        detail: %Error{reason: :transport_error, detail: :econnrefused}
      }

      log =
        capture_log(fn ->
          {:ok, 100} = ManualTimer.fire_next(timer)
          assert_receive {^tag, {:error, ^expected_err}}, 5_000

          assert_receive {:DOWN, ^coord_mon, :process, ^coord_pid, {:shutdown, ^expected_err}},
                         5_000
        end)

      assert log =~ "monitor reconnect attempts exhausted"
      refute_receive {^tag, _}, 50
      assert ManualTimer.pending(timer) == []

      # Documented recovery: terminate_child + restart_child on parent_sup
      :ok = FakeTransport.set_connect_result(ep, :ok)
      assert :ok = Supervisor.terminate_child(parent_sup, name)
      peer2 = Task.async(fn -> accept_listen(ep, [attached_frame(8, "UDID-RECOVERED")]) end)
      assert {:ok, _restarted_sup} = Supervisor.restart_child(parent_sup, name)
      _sock2 = Task.await(peer2, 5_000)

      Sync.wait_until(fn ->
        match?({:ok, [%Device{id: 8, udid: "UDID-RECOVERED"}]}, Monitor.devices(name))
      end)
    end

    test "stays alive in :closed on exhaustion when stop_on_close?: false" do
      {:ok, ep} = FakeTransport.start_link()
      {:ok, timer} = ManualTimer.start_link(notify: self())

      peer = Task.async(fn -> accept_listen(ep) end)

      {_sup, name} =
        start_reconnecting_monitor(
          endpoint: ep,
          timer: timer,
          random: fn -> 1_000 end,
          stop_on_close?: false,
          reconnect: [initial_delay: 50, max_delay: 500, jitter: 0.0, max_attempts: 1]
        )

      sock = Task.await(peer, 5_000)
      coord_pid = Process.whereis(name)

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(name, tag)

      :ok = FakeTransport.set_connect_result(ep, {:error, :econnrefused})
      :ok = FakeTransport.peer_close(sock)

      assert_receive {^tag, {:disconnected, %Error{reason: :closed}}}, 5_000
      assert_receive {:timer_scheduled, _, 50}, 5_000

      expected_err = %Error{
        reason: :reconnect_exhausted,
        detail: %Error{reason: :transport_error, detail: :econnrefused}
      }

      log =
        capture_log(fn ->
          {:ok, 50} = ManualTimer.fire_next(timer)
          assert_receive {^tag, {:error, ^expected_err}}, 5_000
          assert {:error, ^expected_err} = Monitor.devices(name)
        end)

      assert log =~
               "entered closed state after terminal error: monitor reconnect attempts exhausted"

      assert Process.alive?(coord_pid)
      assert {:error, ^expected_err} = Monitor.subscribe(name, :late)
      assert {:monitors, []} = Process.info(coord_pid, :monitors)
    end

    test "treats non-retryable :usbmux_error on reconnect as immediate terminal failure" do
      {:ok, ep} = FakeTransport.start_link()
      {:ok, timer} = ManualTimer.start_link(notify: self())

      peer = Task.async(fn -> accept_listen(ep) end)

      {_sup, name} =
        start_reconnecting_monitor(
          endpoint: ep,
          timer: timer,
          stop_on_close?: true,
          reconnect: [initial_delay: 50, max_delay: 500, jitter: 0.0, max_attempts: :infinity]
        )

      sock = Task.await(peer, 5_000)
      coord_pid = Process.whereis(name)
      coord_mon = Process.monitor(coord_pid)

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(name, tag)

      :ok = FakeTransport.peer_close(sock)
      assert_receive {^tag, {:disconnected, %Error{reason: :closed}}}, 5_000
      assert_receive {:timer_scheduled, _, 50}, 5_000

      {:ok, 50} = ManualTimer.fire_next(timer)

      {:ok, sock2, {:tuple_frame, %{tag: 1, payload: %{"MessageType" => "Listen"}}}} =
        FakeTransport.peer_recv_any(ep, 5_000)

      expected_err = %Error{reason: :usbmux_error, detail: :bad_command}

      log =
        capture_log(fn ->
          :ok = FakeTransport.peer_send(sock2, result_frame(1))
          assert_receive {^tag, {:error, ^expected_err}}, 5_000

          assert_receive {:DOWN, ^coord_mon, :process, ^coord_pid, {:shutdown, ^expected_err}},
                         5_000
        end)

      assert log =~ "usbmuxd error"
      assert ManualTimer.pending(timer) == []
    end

    test "treats non-retryable :invalid_frame on a live stream as immediate terminal failure without retrying" do
      {:ok, ep} = FakeTransport.start_link()
      {:ok, timer} = ManualTimer.start_link(notify: self())

      peer =
        Task.async(fn ->
          {:ok, sock, _listen} = FakeTransport.peer_recv_any(ep, 5_000)
          {:ok, ack} = Mux.encode(%{tag: 1, payload: %{"MessageType" => "Result", "Number" => 0}})
          :ok = FakeTransport.peer_send(sock, ack)
          sock
        end)

      {_sup, name} =
        start_reconnecting_monitor(
          endpoint: ep,
          codec: Mux,
          timer: timer,
          stop_on_close?: true,
          reconnect: [initial_delay: 50, max_delay: 500, jitter: 0.0]
        )

      sock = Task.await(peer, 5_000)
      coord_pid = Process.whereis(name)
      coord_mon = Process.monitor(coord_pid)

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(name, tag)

      bad_small_header =
        <<4::unsigned-little-32, 1::unsigned-little-32, 8::unsigned-little-32,
          0::unsigned-little-32>>

      expected_err = %Error{reason: :invalid_frame, detail: :size_too_small}

      log =
        capture_log(fn ->
          :ok = FakeTransport.peer_send(sock, bad_small_header)
          assert_receive {^tag, {:error, ^expected_err}}, 5_000

          assert_receive {:DOWN, ^coord_mon, :process, ^coord_pid, {:shutdown, ^expected_err}},
                         5_000
        end)

      assert log =~ "invalid wire frame"
      refute_receive {^tag, {:disconnected, _}}, 50
      assert ManualTimer.history(timer) == []
    end
  end

  describe "calls, subscriptions, unsubscribe, and subscriber :DOWN during :reconnecting" do
    test "handles devices/1, new/duplicate subscribe/2, unsubscribe/2, and subscriber :DOWN during backoff and mid-connect" do
      {:ok, ep} = FakeTransport.start_link()
      {:ok, timer} = ManualTimer.start_link(notify: self())

      peer = Task.async(fn -> accept_listen(ep) end)

      {_sup, name} =
        start_reconnecting_monitor(
          endpoint: ep,
          timer: timer,
          reconnect: [initial_delay: 100, max_delay: 1_000, jitter: 0.0]
        )

      sock1 = Task.await(peer, 5_000)
      tag1 = make_ref()
      assert {:ok, []} = Monitor.subscribe(name, tag1)

      # Attach and detach a device before outage so we verify forwarding and stale clearing
      :ok = FakeTransport.peer_send(sock1, attached_frame(1, "UDID-STALE"))
      assert_receive {^tag1, {:attached, %Device{id: 1, udid: "UDID-STALE"}}}, 5_000
      :ok = FakeTransport.peer_send(sock1, attached_frame(99, "UDID-TEMP"))
      assert_receive {^tag1, {:attached, %Device{id: 99, udid: "UDID-TEMP"}}}, 5_000
      :ok = FakeTransport.peer_send(sock1, detached_frame(99))
      assert_receive {^tag1, {:detached, %Device{id: 99, udid: "UDID-TEMP"}}}, 5_000
      assert {:ok, [%Device{id: 1}]} = Monitor.devices(name)

      # Drop stream -> enters backoff
      :ok = FakeTransport.peer_close(sock1)
      assert_receive {^tag1, {:disconnected, %Error{reason: :closed}}}, 5_000
      refute_receive {^tag1, {:detached, _}}, 50
      assert_receive {:timer_scheduled, _, 100}, 5_000

      assert {:error, %Error{reason: :disconnected, detail: %Error{reason: :closed}}} =
               Monitor.devices(name)

      tag2 = make_ref()
      assert {:ok, []} = Monitor.subscribe(name, tag2)
      assert_received {^tag2, {:disconnected, %Error{reason: :closed}}}

      # Duplicate subscribe for same {pid, tag2} is idempotent and does NOT resend :disconnected
      assert {:ok, []} = Monitor.subscribe(name, tag2)
      refute_received {^tag2, {:disconnected, _}}

      # Subscriber that exits during backoff is cleaned up immediately
      parent = self()

      doomed =
        spawn(fn ->
          {:ok, []} = Monitor.subscribe(name, :doomed_tag)
          send(parent, :doomed_ready)
          receive do: (:die -> exit(:boom))
        end)

      assert_receive :doomed_ready, 5_000
      doomed_mon = Process.monitor(doomed)
      send(doomed, :die)
      assert_receive {:DOWN, ^doomed_mon, :process, ^doomed, :boom}, 5_000

      assert :ok = Monitor.unsubscribe(name, tag1)

      # Fire timer to enter mid-connect (worker blocks awaiting Listen Result)
      {:ok, 100} = ManualTimer.fire_next(timer)

      {:ok, sock2, {:tuple_frame, %{tag: 1, payload: %{"MessageType" => "Listen"}}}} =
        FakeTransport.peer_recv_any(ep, 5_000)

      tag3 = make_ref()
      assert {:ok, []} = Monitor.subscribe(name, tag3)
      assert_received {^tag3, {:disconnected, %Error{reason: :closed}}}
      assert :ok = Monitor.unsubscribe(name, tag3)

      :ok = FakeTransport.peer_send(sock2, result_frame(0))
      :ok = FakeTransport.peer_send(sock2, attached_frame(2, "UDID-NEW"))

      assert_receive {^tag2, :reconnected}, 5_000
      assert_receive {^tag2, {:attached, %Device{id: 2, udid: "UDID-NEW"}}}, 5_000
      refute_receive {^tag1, _}, 50
      refute_receive {^tag3, _}, 50

      coord_pid = Process.whereis(name)

      Sync.wait_until(fn ->
        length(:sys.get_state(coord_pid).subscribers) == 1
      end)
    end
  end

  describe "shutdown, timer cancellation, worker crash, and Coordinator crash recovery" do
    test "Monitor.stop/1 during backoff cancels pending timer and notifies subscribers with :closed" do
      {:ok, ep} = FakeTransport.start_link()
      {:ok, timer} = ManualTimer.start_link(notify: self())

      peer = Task.async(fn -> accept_listen(ep) end)

      {_sup, name} =
        start_reconnecting_monitor(
          endpoint: ep,
          timer: timer,
          reconnect: [initial_delay: 100, max_delay: 1_000, jitter: 0.0]
        )

      sock = Task.await(peer, 5_000)
      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(name, tag)

      :ok = FakeTransport.peer_close(sock)
      assert_receive {^tag, {:disconnected, %Error{reason: :closed}}}, 5_000
      assert_receive {:timer_scheduled, timer_ref, 100}, 5_000

      assert :ok = Monitor.stop(name)
      assert_receive {:timer_cancelled, ^timer_ref}, 5_000
      assert_receive {^tag, :closed}, 5_000
      refute_receive {^tag, _}, 50
      assert ManualTimer.pending(timer) == []
    end

    test "Supervisor.stop/1 after reconnect shuts down cleanly without deadlock or spurious :disconnected" do
      {:ok, ep} = FakeTransport.start_link()
      {:ok, timer} = ManualTimer.start_link(notify: self())

      peer = Task.async(fn -> accept_listen(ep) end)

      {sup, name} =
        start_reconnecting_monitor(
          endpoint: ep,
          timer: timer,
          reconnect: [initial_delay: 100, max_delay: 1_000, jitter: 0.0]
        )

      sock1 = Task.await(peer, 5_000)
      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(name, tag)

      :ok = FakeTransport.peer_close(sock1)
      assert_receive {^tag, {:disconnected, %Error{reason: :closed}}}, 5_000
      assert_receive {:timer_scheduled, _, 100}, 5_000

      {:ok, 100} = ManualTimer.fire_next(timer)
      _sock2 = accept_listen(ep)
      assert_receive {^tag, :reconnected}, 5_000

      assert :ok = Supervisor.stop(sup, :normal, 5_000)
      assert_receive {^tag, :closed}, 5_000
      refute_receive {^tag, {:disconnected, _}}, 50
      refute_receive {^tag, _}, 50
      Sync.wait_until(fn -> active_socket_count(ep) == 0 end)
    end

    test "Supervisor.stop/1 calls custom transport.close/1 and still delivers :closed if close/1 raises" do
      {:ok, timer} = ManualTimer.start_link(notify: self())

      # 1. Normal custom transport: transport.close/1 is invoked cleanly via trap_exit?: true
      {sup1, name1} =
        start_reconnecting_monitor(
          transport: RecordingCloseTransport,
          endpoint: {self(), []},
          timer: timer,
          reconnect: [initial_delay: 100, max_delay: 1_000, jitter: 0.0]
        )

      tag1 = make_ref()
      assert {:ok, []} = Monitor.subscribe(name1, tag1)
      assert :ok = Supervisor.stop(sup1, :normal, 5_000)
      assert_receive {^tag1, :closed}, 5_000
      assert_receive :transport_closed, 5_000

      # 2. Raising close/1: subscriber STILL receives :closed before worker teardown
      {sup2, name2} =
        start_reconnecting_monitor(
          transport: RecordingCloseTransport,
          endpoint: {self(), [raise_on_close?: true]},
          timer: timer,
          reconnect: [initial_delay: 100, max_delay: 1_000, jitter: 0.0]
        )

      tag2 = make_ref()
      assert {:ok, []} = Monitor.subscribe(name2, tag2)

      _log =
        capture_log(fn ->
          assert :ok = Supervisor.stop(sup2, :normal, 5_000)
        end)

      assert_receive {^tag2, :closed}, 5_000
      assert_receive :transport_closed, 5_000
    end

    test "Supervisor.stop/1 mid-connect terminates without deadlock and closes socket" do
      {:ok, ep} = FakeTransport.start_link()
      {:ok, timer} = ManualTimer.start_link(notify: self())

      {sup, name} =
        start_reconnecting_monitor(
          endpoint: ep,
          timer: timer,
          reconnect: [initial_delay: 100, max_delay: 1_000, jitter: 0.0, retry_initial?: true]
        )

      {:ok, _sock, {:tuple_frame, %{tag: 1, payload: %{"MessageType" => "Listen"}}}} =
        FakeTransport.peer_recv_any(ep, 5_000)

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(name, tag)
      assert_received {^tag, {:disconnected, %Error{reason: :disconnected}}}

      assert :ok = Supervisor.stop(sup, :normal, 5_000)
      assert_receive {^tag, :closed}, 5_000
      Sync.wait_until(fn -> active_socket_count(ep) == 0 end)
    end

    test "worker crash and external WorkerSupervisor termination while :listening both trigger reconnect" do
      {:ok, ep} = FakeTransport.start_link()
      {:ok, timer} = ManualTimer.start_link(notify: self())

      peer = Task.async(fn -> accept_listen(ep) end)

      {sup, name} =
        start_reconnecting_monitor(
          endpoint: ep,
          timer: timer,
          reconnect: [initial_delay: 80, max_delay: 400, jitter: 0.0]
        )

      _sock1 = Task.await(peer, 5_000)
      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(name, tag)

      # 1. Brutal worker crash (:DOWN with :killed) while :listening
      [worker1] = current_worker_pids(sup)
      Process.exit(worker1, :kill)

      assert_receive {^tag, {:disconnected, %Error{reason: :transport_error, detail: :killed}}},
                     5_000

      assert_receive {:timer_scheduled, _, 80}, 5_000

      {:ok, 80} = ManualTimer.fire_next(timer)
      _sock2 = accept_listen(ep, [attached_frame(2, "UDID-AFTER-KILL")])

      assert [
               :reconnected,
               {:attached, %Device{id: 2, udid: "UDID-AFTER-KILL"}}
             ] = recv_tag_events(tag, 2)

      # 2. External DynamicSupervisor.terminate_child (:shutdown) while :listening also reconnects
      [worker2] = current_worker_pids(sup)
      assert :ok = DynamicSupervisor.terminate_child(worker_supervisor_pid(sup), worker2)

      assert_receive {^tag, {:disconnected, %Error{reason: :closed}}}, 5_000
      assert_receive {:timer_scheduled, _, 80}, 5_000

      {:ok, 80} = ManualTimer.fire_next(timer)
      _sock3 = accept_listen(ep, [attached_frame(3, "UDID-AFTER-TERM")])

      assert [
               :reconnected,
               {:attached, %Device{id: 3, udid: "UDID-AFTER-TERM"}}
             ] = recv_tag_events(tag, 2)
    end

    test "WorkerSupervisor crash restarts both children via :rest_for_one, delivers :closed, and recovers across a subsequent Coordinator crash" do
      {:ok, ep} = FakeTransport.start_link()
      {:ok, timer} = ManualTimer.start_link(notify: self())

      peer = Task.async(fn -> accept_listen(ep, [attached_frame(1, "UDID-WS-1")]) end)

      {sup, name} =
        start_reconnecting_monitor(
          endpoint: ep,
          timer: timer,
          reconnect: [initial_delay: 80, max_delay: 400, jitter: 0.0]
        )

      _sock1 = Task.await(peer, 5_000)
      Sync.wait_until(fn -> match?({:ok, [%Device{id: 1}]}, Monitor.devices(name)) end)

      tag = make_ref()
      assert {:ok, [%Device{id: 1}]} = Monitor.subscribe(name, tag)

      ws1 = worker_supervisor_pid(sup)
      coord1 = Process.whereis(name)

      # 1. Kill WorkerSupervisor -> :rest_for_one shuts down Coordinator (sending :closed),
      # restarts WorkerSupervisor under the same :via ETS name, restarts Coordinator, and reconnects.
      _log =
        capture_log(fn ->
          Process.exit(ws1, :kill)
          assert_receive {^tag, :closed}, 5_000

          Sync.wait_until(fn ->
            ws2 = worker_supervisor_pid(sup)
            coord2 = Process.whereis(name)
            is_pid(ws2) and ws2 != ws1 and is_pid(coord2) and coord2 != coord1
          end)
        end)

      sock2 = wait_for_listen(ep, [attached_frame(2, "UDID-WS-2")])

      Sync.wait_until(fn ->
        match?({:ok, [%Device{id: 2, udid: "UDID-WS-2"}]}, Monitor.devices(name))
      end)

      assert active_socket_count(ep) == 1
      ws2 = worker_supervisor_pid(sup)
      coord2 = Process.whereis(name)

      # 2. Kill Coordinator AFTER the WorkerSupervisor restart -> resolves live ws2 via :via
      # and adopts the live 2nd-gen Server.Monitor with zero socket churn and zero parent calls!
      Process.exit(coord2, :kill)

      Sync.wait_until(fn ->
        coord3 = Process.whereis(name)
        is_pid(coord3) and coord3 != coord2
      end)

      assert worker_supervisor_pid(sup) == ws2
      assert {:ok, [%Device{id: 2, udid: "UDID-WS-2"}]} = Monitor.devices(name)
      assert active_socket_count(ep) == 1
      _ = sock2
    end

    test "Coordinator crash-and-restart under retry_initial?: true adopts the live worker with zero socket churn" do
      {:ok, ep} = FakeTransport.start_link()
      {:ok, timer} = ManualTimer.start_link(notify: self())

      {_sup, name} =
        start_reconnecting_monitor(
          endpoint: ep,
          timer: timer,
          reconnect: [initial_delay: 80, max_delay: 400, jitter: 0.0, retry_initial?: true]
        )

      _sock = accept_listen(ep, [attached_frame(11, "UDID-RETRY-INIT")])
      Sync.wait_until(fn -> match?({:ok, [%Device{id: 11}]}, Monitor.devices(name)) end)
      assert active_socket_count(ep) == 1

      coord1 = Process.whereis(name)
      Process.exit(coord1, :kill)

      Sync.wait_until(fn ->
        pid = Process.whereis(name)
        is_pid(pid) and pid != coord1 and match?({:ok, [%Device{id: 11}]}, Monitor.devices(name))
      end)

      assert active_socket_count(ep) == 1
    end

    test "Coordinator crash-and-restart adopts live worker cleanly both before and after a reconnect" do
      {:ok, ep} = FakeTransport.start_link()
      {:ok, timer} = ManualTimer.start_link(notify: self())

      peer = Task.async(fn -> accept_listen(ep) end)

      {_sup, name} =
        start_reconnecting_monitor(
          endpoint: ep,
          timer: timer,
          reconnect: [initial_delay: 100, max_delay: 1_000, jitter: 0.0]
        )

      sock1 = Task.await(peer, 5_000)
      :ok = FakeTransport.peer_send(sock1, attached_frame(1, "UDID-1"))
      Sync.wait_until(fn -> match?({:ok, [%Device{id: 1}]}, Monitor.devices(name)) end)

      # Monitor Coordinator to observe crash and verify subscriber re-subscription after restart
      coord1 = Process.whereis(name)
      coord1_mon = Process.monitor(coord1)
      tag1 = make_ref()
      assert {:ok, [%Device{id: 1}]} = Monitor.subscribe(name, tag1)

      # 1. Kill Coordinator during first-gen Server.Monitor -> adopts live 1st-gen Server.Monitor!
      Process.exit(coord1, :kill)
      assert_receive {:DOWN, ^coord1_mon, :process, ^coord1, :killed}, 5_000

      Sync.wait_until(fn ->
        pid = Process.whereis(name)
        is_pid(pid) and pid != coord1
      end)

      assert {:ok, [%Device{id: 1, udid: "UDID-1"}]} = Monitor.devices(name)
      assert active_socket_count(ep) == 1

      # 2. Trigger a reconnect so 2nd-gen Server.Monitor replaces 1st-gen
      :ok = FakeTransport.peer_close(sock1)
      assert_receive {:timer_scheduled, _, 100}, 5_000
      {:ok, 100} = ManualTimer.fire_next(timer)
      sock2 = accept_listen(ep, [attached_frame(2, "UDID-2")])

      Sync.wait_until(fn -> match?({:ok, [%Device{id: 2}]}, Monitor.devices(name)) end)
      assert active_socket_count(ep) == 1

      # 3. Kill Coordinator AFTER reconnect -> adopts live 2nd-gen Server.Monitor with zero socket churn!
      coord2 = Process.whereis(name)
      Process.exit(coord2, :kill)

      Sync.wait_until(fn ->
        pid = Process.whereis(name)
        is_pid(pid) and pid != coord2
      end)

      assert {:ok, [%Device{id: 2, udid: "UDID-2"}]} = Monitor.devices(name)
      assert active_socket_count(ep) == 1
      _ = sock2
    end

    test "retry_initial?: true starts immediately without blocking and connects once endpoint recovers" do
      {:ok, ep} = FakeTransport.start_link(connect_result: {:error, :econnrefused})
      {:ok, timer} = ManualTimer.start_link(notify: self())

      {_sup, name} =
        start_reconnecting_monitor(
          endpoint: ep,
          timer: timer,
          reconnect: [initial_delay: 75, max_delay: 300, jitter: 0.0, retry_initial?: true]
        )

      assert_receive {:timer_scheduled, _, 75}, 5_000

      assert {:error,
              %Error{
                reason: :disconnected,
                detail: %Error{reason: :transport_error, detail: :econnrefused}
              }} = Monitor.devices(name)

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(name, tag)

      assert_received {^tag,
                       {:disconnected, %Error{reason: :transport_error, detail: :econnrefused}}}

      :ok = FakeTransport.set_connect_result(ep, :ok)
      {:ok, 75} = ManualTimer.fire_next(timer)
      _sock = accept_listen(ep, [attached_frame(5, "UDID-BOOT")])

      assert [
               :reconnected,
               {:attached, %Device{id: 5, udid: "UDID-BOOT"}}
             ] = recv_tag_events(tag, 2)

      assert {:ok, [%Device{id: 5, udid: "UDID-BOOT"}]} = Monitor.devices(name)
    end
  end

  defp recv_tag_events(tag, count, timeout \\ 5_000) do
    for _ <- 1..count do
      receive do
        {^tag, event} -> event
      after
        timeout -> flunk("timed out waiting for event on tag #{inspect(tag)}")
      end
    end
  end

  defp wait_for_listen(ep, initial_frames) do
    deadline = System.monotonic_time(:millisecond) + 5_000
    do_wait_for_listen(ep, initial_frames, deadline)
  end

  defp do_wait_for_listen(ep, initial_frames, deadline) do
    case FakeTransport.peer_take_sent_any(ep) do
      {:ok, sock, {:tuple_frame, %{tag: 1, payload: %{"MessageType" => "Listen"}}}} ->
        :ok = FakeTransport.peer_send(sock, result_frame(0))
        Enum.each(initial_frames, fn frame -> :ok = FakeTransport.peer_send(sock, frame) end)
        sock

      :empty ->
        if System.monotonic_time(:millisecond) < deadline do
          Process.sleep(5)
          do_wait_for_listen(ep, initial_frames, deadline)
        else
          flunk("timed out waiting for Listen frame on FakeTransport")
        end
    end
  end
end
