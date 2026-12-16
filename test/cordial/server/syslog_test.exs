defmodule Cordial.Server.SyslogTest do
  use ExUnit.Case, async: true

  alias Cordial.Error
  alias Cordial.Server.Syslog
  alias Cordial.Test.{FakeTransport, Sync}

  defmodule RecordingTransport do
    @behaviour Cordial.Transport

    defmodule Sock do
      defstruct [:inner, :observer]
    end

    @impl true
    def connect({endpoint, observer}) do
      case FakeTransport.connect(endpoint) do
        {:ok, inner} -> {:ok, %Sock{inner: inner, observer: observer}}
        {:error, reason} -> {:error, reason}
      end
    end

    @impl true
    def send(%Sock{inner: inner}, payload), do: FakeTransport.send(inner, payload)

    @impl true
    def recv(%Sock{inner: inner}, len, timeout), do: FakeTransport.recv(inner, len, timeout)

    @impl true
    def setopts(%Sock{inner: inner, observer: observer}, opts) do
      Kernel.send(observer, {:transport_setopts, opts})
      FakeTransport.setopts(inner, opts)
    end

    @impl true
    def controlling_process(%Sock{inner: inner}, pid),
      do: FakeTransport.controlling_process(inner, pid)

    @impl true
    def upgrade_tls(%Sock{inner: inner, observer: observer}, creds) do
      case FakeTransport.upgrade_tls(inner, creds) do
        {:ok, upgraded} -> {:ok, %Sock{inner: upgraded, observer: observer}}
        {:error, reason} -> {:error, reason}
      end
    end

    @impl true
    def close(%Sock{inner: inner, observer: observer}) do
      Kernel.send(observer, :transport_closed)
      FakeTransport.close(inner)
    end

    @impl true
    def handle_msg(msg, %Sock{inner: inner}), do: FakeTransport.handle_msg(msg, inner)
  end

  defmodule ProcessBackedTransport do
    @behaviour Cordial.Transport

    @impl true
    def connect({sock_pid, observer}) do
      mon_ref = Process.monitor(sock_pid)
      {:ok, %{pid: sock_pid, mon_ref: mon_ref, observer: observer}}
    end

    @impl true
    def send(_sock, _payload), do: {:error, :unsupported}

    @impl true
    def recv(_sock, _len, _timeout), do: {:error, :unsupported}

    @impl true
    def setopts(_sock, active: :once), do: :ok
    def setopts(_sock, _opts), do: {:error, :einval}

    @impl true
    def controlling_process(_sock, _pid), do: :ok

    @impl true
    def upgrade_tls(_sock, _creds), do: {:error, :unsupported}

    @impl true
    def close(%{mon_ref: mon_ref, observer: observer}) do
      Process.demonitor(mon_ref, [:flush])
      Kernel.send(observer, :process_transport_closed)
      :ok
    end

    @impl true
    def handle_msg({:DOWN, mon_ref, :process, pid, _reason}, %{mon_ref: mon_ref, pid: pid}),
      do: :closed

    def handle_msg(_msg, _sock), do: :ignore
  end

  defmodule HandoffPushTransport do
    @behaviour Cordial.Transport

    @impl true
    def connect({owner_agent, observer}) do
      ref = make_ref()
      :ok = Agent.update(owner_agent, fn _ -> self() end)
      {:ok, %{ref: ref, owner_agent: owner_agent, observer: observer}}
    end

    @impl true
    def send(_sock, _payload), do: {:error, :unsupported}

    @impl true
    def recv(_sock, _len, _timeout), do: {:error, :unsupported}

    @impl true
    def setopts(%{observer: observer}, active: :once) do
      Kernel.send(observer, {:handoff_setopts, [active: :once]})
      :ok
    end

    def setopts(_sock, _opts), do: {:error, :einval}

    @impl true
    def controlling_process(%{owner_agent: owner_agent}, pid) when is_pid(pid) do
      :ok = Agent.update(owner_agent, fn _ -> pid end)
      :ok
    end

    @impl true
    def upgrade_tls(_sock, _creds), do: {:error, :unsupported}

    @impl true
    def close(%{ref: ref, observer: observer}) do
      Kernel.send(observer, {:handoff_closed, ref})
      :ok
    end

    @impl true
    def handle_msg({:handoff, ref, :closed}, %{ref: ref}), do: :closed
    def handle_msg({:handoff, ref, {:error, reason}}, %{ref: ref}), do: {:error, reason}
    def handle_msg({:handoff, ref, {:data, chunk}}, %{ref: ref}), do: {:data, chunk}
    def handle_msg(_msg, _sock), do: :ignore

    def push_to_owner(%{ref: ref, owner_agent: owner_agent}, event) do
      owner = Agent.get(owner_agent, & &1)
      Kernel.send(owner, {:handoff, ref, event})
      :ok
    end
  end

  defmodule FailArmTransport do
    @behaviour Cordial.Transport

    @impl true
    def connect({endpoint, observer}) do
      case FakeTransport.connect(endpoint) do
        {:ok, inner} -> {:ok, {inner, observer, :fail_first}}
        {:error, reason} -> {:error, reason}
      end
    end

    @impl true
    def send({inner, _obs, _mode}, payload), do: FakeTransport.send(inner, payload)

    @impl true
    def recv({inner, _obs, _mode}, len, timeout), do: FakeTransport.recv(inner, len, timeout)

    @impl true
    def setopts({_inner, _obs, :fail_first}, _opts), do: {:error, :econnreset}

    def setopts({inner, _obs, :ok_then_fail}, _opts),
      do: FakeTransport.setopts(inner, active: :once)

    @impl true
    def controlling_process({inner, _obs, _mode}, pid),
      do: FakeTransport.controlling_process(inner, pid)

    @impl true
    def upgrade_tls({inner, obs, mode}, creds) do
      case FakeTransport.upgrade_tls(inner, creds) do
        {:ok, upgraded} -> {:ok, {upgraded, obs, mode}}
        {:error, reason} -> {:error, reason}
      end
    end

    @impl true
    def close({inner, observer, _mode}) do
      Kernel.send(observer, :fail_arm_closed)
      FakeTransport.close(inner)
    end

    @impl true
    def handle_msg(msg, {inner, _obs, _mode}), do: FakeTransport.handle_msg(msg, inner)
  end

  defmodule FailAfterFirstArmTransport do
    @behaviour Cordial.Transport

    @impl true
    def connect({endpoint, counter}) do
      case FakeTransport.connect(endpoint) do
        {:ok, inner} -> {:ok, {inner, counter}}
        {:error, reason} -> {:error, reason}
      end
    end

    @impl true
    def send({inner, _counter}, payload), do: FakeTransport.send(inner, payload)

    @impl true
    def recv({inner, _counter}, len, timeout), do: FakeTransport.recv(inner, len, timeout)

    @impl true
    def setopts({inner, counter}, opts) do
      n = Agent.get_and_update(counter, fn count -> {count, count + 1} end)

      if n == 0 do
        FakeTransport.setopts(inner, opts)
      else
        {:error, :epipe}
      end
    end

    @impl true
    def controlling_process({inner, _counter}, pid),
      do: FakeTransport.controlling_process(inner, pid)

    @impl true
    def upgrade_tls({inner, counter}, creds) do
      case FakeTransport.upgrade_tls(inner, creds) do
        {:ok, upgraded} -> {:ok, {upgraded, counter}}
        {:error, reason} -> {:error, reason}
      end
    end

    @impl true
    def close({inner, _counter}), do: FakeTransport.close(inner)

    @impl true
    def handle_msg(msg, {inner, _counter}), do: FakeTransport.handle_msg(msg, inner)
  end

  describe "supervision and ownership transfer" do
    test "child_spec uses restart: :temporary and worker runs unlinked from consumer" do
      spec = Syslog.child_spec(transport: FakeTransport, into: self(), tag: :log)
      assert spec.restart == :temporary

      assert spec.start ==
               {Syslog, :start_link, [[transport: FakeTransport, into: self(), tag: :log]]}

      {:ok, sup} = start_supervised({DynamicSupervisor, strategy: :one_for_one})
      {:ok, endpoint} = FakeTransport.start_link(notify: self())
      tag = make_ref()

      {:ok, worker} =
        DynamicSupervisor.start_child(
          sup,
          {Syslog, transport: FakeTransport, into: self(), tag: tag, active: :once}
        )

      {:links, worker_links} = Process.info(worker, :links)
      refute self() in worker_links
      assert sup in worker_links

      mon = Process.monitor(worker)
      assert :ok = Syslog.connect(worker, endpoint)
      assert_receive {:fake_transport_connected, _sock_id}

      # Peer error terminates worker without killing consumer or restarting under supervisor.
      assert :ok = FakeTransport.peer_error(endpoint, :econnreset)
      assert_receive {^tag, {:error, %Error{reason: :transport_error, detail: :econnreset}}}
      assert_receive {:DOWN, ^mon, :process, ^worker, :normal}
      assert :sys.get_state(endpoint).connections == []
      Sync.assert_no_children(sup)
    end

    test "attach/3 transfers socket ownership before arming active: :once" do
      {:ok, endpoint} = FakeTransport.start_link(notify: self())
      {:ok, inner_sock} = FakeTransport.connect(endpoint)
      assert_receive {:fake_transport_connected, sock_id}

      sock = %RecordingTransport.Sock{inner: inner_sock, observer: self()}
      tag = make_ref()

      {:ok, worker} =
        Syslog.start_link(
          transport: RecordingTransport,
          into: self(),
          tag: tag,
          active: :once
        )

      # Socket has not been attached or armed during init/1.
      refute_receive {:transport_setopts, _}, 50

      assert :ok = RecordingTransport.controlling_process(sock, worker)
      assert :ok = Syslog.attach(worker, sock)
      assert_receive {:transport_setopts, [active: :once]}

      assert :ok = FakeTransport.peer_send(endpoint, <<"hello", 0>>)
      assert_receive {^tag, {:syslog, "hello"}}
      refute_receive {:transport_setopts, _}, 50

      assert :ok = Syslog.stop(worker)
      assert_receive :transport_closed
      assert_receive {:fake_transport_closed, ^sock_id}
      assert_receive {^tag, :closed}
    end

    test "preserves terminal close arriving after controlling_process/2 and before attach/3" do
      for initial_active <- [false, 0, :once, true] do
        {:ok, sup} = start_supervised({DynamicSupervisor, strategy: :one_for_one}, id: make_ref())
        {:ok, owner_agent} = Agent.start_link(fn -> nil end)
        {:ok, sock} = HandoffPushTransport.connect({owner_agent, self()})
        tag = make_ref()

        {:ok, worker} =
          DynamicSupervisor.start_child(
            sup,
            {Syslog,
             transport: HandoffPushTransport, into: self(), tag: tag, active: initial_active}
          )

        mon = Process.monitor(worker)
        assert :ok = HandoffPushTransport.controlling_process(sock, worker)

        # Peer closes after ownership transfer but before attach/3 runs.
        assert :ok = HandoffPushTransport.push_to_owner(sock, :closed)
        # Ensure the worker processed the pre-attach message before attach/3 runs.
        _ = :sys.get_state(worker)

        assert :ok = Syslog.attach(worker, sock)
        assert_receive {^tag, :closed}
        assert_receive {:handoff_closed, ref}
        assert ref == sock.ref
        assert_receive {:DOWN, ^mon, :process, ^worker, :normal}
        refute_receive {:handoff_setopts, _}, 50
        refute_receive {^tag, :closed}, 50
      end
    end

    test "preserves terminal errors during handoff before attach/3 with active: false" do
      custom_err = Error.new(:protocol_error, :peer_reset)

      cases = [
        {:econnreset, {:error, %Error{reason: :transport_error, detail: :econnreset}}},
        {custom_err, {:error, custom_err}},
        {:closed, :closed},
        {Error.new(:closed), :closed}
      ]

      for {reason, expected_event} <- cases do
        {:ok, sup} = start_supervised({DynamicSupervisor, strategy: :one_for_one}, id: make_ref())
        {:ok, owner_agent} = Agent.start_link(fn -> nil end)
        {:ok, sock} = HandoffPushTransport.connect({owner_agent, self()})
        tag = make_ref()

        {:ok, worker} =
          DynamicSupervisor.start_child(
            sup,
            {Syslog, transport: HandoffPushTransport, into: self(), tag: tag, active: false}
          )

        mon = Process.monitor(worker)
        assert :ok = HandoffPushTransport.controlling_process(sock, worker)
        assert :ok = HandoffPushTransport.push_to_owner(sock, {:error, reason})
        _ = :sys.get_state(worker)

        assert :ok = Syslog.attach(worker, sock)
        assert_receive {^tag, ^expected_event}
        assert_receive {:handoff_closed, ref}
        assert ref == sock.ref
        assert_receive {:DOWN, ^mon, :process, ^worker, :normal}
        refute_receive {^tag, _}, 50
      end
    end

    test "ignores unrelated pre-attach messages and preserves FIFO order for terminal events" do
      {:ok, sup} = start_supervised({DynamicSupervisor, strategy: :one_for_one})
      {:ok, owner_agent} = Agent.start_link(fn -> nil end)
      {:ok, sock} = HandoffPushTransport.connect({owner_agent, self()})
      other_ref = make_ref()
      tag = make_ref()

      {:ok, worker} =
        DynamicSupervisor.start_child(
          sup,
          {Syslog, transport: HandoffPushTransport, into: self(), tag: tag, active: false}
        )

      assert :ok = HandoffPushTransport.controlling_process(sock, worker)

      # Unrelated messages and terminal events for other sockets must not close the attached stream.
      send(worker, {:unrelated, :noise})
      send(worker, {:handoff, other_ref, :closed})
      send(worker, {:DOWN, make_ref(), :process, self(), :normal})
      _ = :sys.get_state(worker)

      assert :ok = Syslog.attach(worker, sock)
      assert :sys.get_state(worker).pending_msgs == []
      refute_receive {^tag, _}, 50
      refute_receive {:handoff_closed, _}, 50

      # Stream remains open and delivers normally once armed.
      assert :ok = Syslog.setopts(worker, active: :once)
      assert_receive {:handoff_setopts, [active: :once]}
      assert :ok = HandoffPushTransport.push_to_owner(sock, {:data, <<"ok", 0>>})
      assert_receive {^tag, {:syslog, "ok"}}

      assert :ok = Syslog.stop(worker)
      assert_receive {:handoff_closed, _}
      assert_receive {^tag, :closed}

      # FIFO check: unrelated message followed by :closed followed by :error delivers :closed first.
      {:ok, owner_agent2} = Agent.start_link(fn -> nil end)
      {:ok, sock2} = HandoffPushTransport.connect({owner_agent2, self()})
      tag2 = make_ref()

      {:ok, worker2} =
        DynamicSupervisor.start_child(
          sup,
          {Syslog, transport: HandoffPushTransport, tag: tag2, active: false}
        )

      mon2 = Process.monitor(worker2)
      assert :ok = HandoffPushTransport.controlling_process(sock2, worker2)
      send(worker2, {:unrelated, :first})
      assert :ok = HandoffPushTransport.push_to_owner(sock2, :closed)
      assert :ok = HandoffPushTransport.push_to_owner(sock2, {:error, :econnreset})
      _ = :sys.get_state(worker2)

      # Omitting :into on start_link binds the caller of attach/3 before notifying.
      assert :ok = Syslog.attach(worker2, sock2)
      assert_receive {^tag2, :closed}
      assert_receive {:handoff_closed, ref2}
      assert ref2 == sock2.ref
      assert_receive {:DOWN, ^mon2, :process, ^worker2, :normal}
      refute_receive {^tag2, _}, 50
    end

    test "connect/3 discards stray pre-connect messages" do
      {:ok, endpoint} = FakeTransport.start_link()
      tag = make_ref()

      {:ok, worker} =
        Syslog.start_link(
          transport: FakeTransport,
          into: self(),
          tag: tag,
          active: false
        )

      send(worker, {:stray, :before_connect})
      _ = :sys.get_state(worker)

      assert :ok = Syslog.connect(worker, endpoint)
      assert :sys.get_state(worker).pending_msgs == []
      refute_receive {^tag, _}, 50

      assert :ok = Syslog.stop(worker)
      assert_receive {^tag, :closed}
    end

    test "stops unattached worker and closes transferred socket when opener dies before attach/3" do
      {:ok, sup} = start_supervised({DynamicSupervisor, strategy: :one_for_one})
      {:ok, endpoint} = FakeTransport.start_link(notify: self())
      test_pid = self()
      tag = make_ref()

      opener =
        spawn(fn ->
          {:ok, sock} = FakeTransport.connect(endpoint)

          {:ok, worker} =
            DynamicSupervisor.start_child(
              sup,
              {Syslog,
               transport: FakeTransport, into: test_pid, opener: self(), tag: tag, active: :once}
            )

          :ok = FakeTransport.controlling_process(sock, worker)
          send(test_pid, {:ready_for_kill, worker})
          Process.sleep(:infinity)
        end)

      assert_receive {:fake_transport_connected, _sock_id}
      assert_receive {:ready_for_kill, worker}
      worker_mon = Process.monitor(worker)

      Process.exit(opener, :kill)

      assert_receive {:DOWN, ^worker_mon, :process, ^worker, :normal}
      Sync.wait_until(fn -> :sys.get_state(endpoint).connections == [] end)
      Sync.assert_no_children(sup)
      refute_receive {^tag, _}, 50
    end

    test "demonitors opener on attach/3 so opener exit leaves consumer in charge" do
      {:ok, sup} = start_supervised({DynamicSupervisor, strategy: :one_for_one})
      {:ok, endpoint} = FakeTransport.start_link(notify: self())
      test_pid = self()
      tag = make_ref()

      {opener, opener_mon} =
        spawn_monitor(fn ->
          {:ok, sock} = FakeTransport.connect(endpoint)

          {:ok, worker} =
            DynamicSupervisor.start_child(
              sup,
              {Syslog,
               transport: FakeTransport, into: test_pid, opener: self(), tag: tag, active: :once}
            )

          :ok = FakeTransport.controlling_process(sock, worker)
          :ok = Syslog.attach(worker, sock)
          send(test_pid, {:attached, worker})
        end)

      assert_receive {:fake_transport_connected, sock_id}
      assert_receive {:attached, worker}
      assert_receive {:DOWN, ^opener_mon, :process, ^opener, :normal}

      assert Process.alive?(worker)
      assert :ok = FakeTransport.peer_send(endpoint, <<"after-opener", 0>>)
      assert_receive {^tag, {:syslog, "after-opener"}}

      worker_mon = Process.monitor(worker)
      assert :ok = Syslog.stop(worker)
      assert_receive {:fake_transport_closed, ^sock_id}
      assert_receive {^tag, :closed}
      assert_receive {:DOWN, ^worker_mon, :process, ^worker, :normal}
    end

    test "closes socket silently if opener dies while attach/3 or connect/3 is queued" do
      {:ok, sup} = start_supervised({DynamicSupervisor, strategy: :one_for_one})
      {:ok, endpoint} = FakeTransport.start_link(notify: self())
      tag = make_ref()

      # 1. attach/3 queued ahead of opener :DOWN closes socket silently without notifying consumer.
      opener1 = spawn(fn -> Process.sleep(:infinity) end)
      opener1_mon = Process.monitor(opener1)
      {:ok, sock} = FakeTransport.connect(endpoint)
      assert_receive {:fake_transport_connected, sock_id}

      {:ok, worker1} =
        DynamicSupervisor.start_child(
          sup,
          {Syslog,
           transport: FakeTransport, into: self(), opener: opener1, tag: tag, active: :once}
        )

      mon1 = Process.monitor(worker1)
      assert :ok = FakeTransport.controlling_process(sock, worker1)

      :sys.suspend(worker1)

      on_exit(fn ->
        if Process.alive?(worker1), do: :sys.resume(worker1)
      end)

      attach_task = Task.async(fn -> Syslog.attach(worker1, sock) end)

      Sync.wait_until(fn ->
        match?({:message_queue_len, n} when n > 0, Process.info(worker1, :message_queue_len))
      end)

      Process.exit(opener1, :kill)
      assert_receive {:DOWN, ^opener1_mon, :process, ^opener1, :killed}

      :sys.resume(worker1)

      assert {:error, %Error{reason: :closed}} = Task.await(attach_task)
      assert_receive {:fake_transport_closed, ^sock_id}
      assert_receive {:DOWN, ^mon1, :process, ^worker1, :normal}
      refute_receive {^tag, _}, 50

      # 2. connect/3 queued ahead of opener :DOWN stops silently without connecting or notifying.
      opener2 = spawn(fn -> Process.sleep(:infinity) end)
      opener2_mon = Process.monitor(opener2)

      {:ok, worker2} =
        DynamicSupervisor.start_child(
          sup,
          {Syslog,
           transport: FakeTransport, into: self(), opener: opener2, tag: tag, active: :once}
        )

      mon2 = Process.monitor(worker2)

      :sys.suspend(worker2)

      on_exit(fn ->
        if Process.alive?(worker2), do: :sys.resume(worker2)
      end)

      connect_task = Task.async(fn -> Syslog.connect(worker2, endpoint) end)

      Sync.wait_until(fn ->
        match?({:message_queue_len, n} when n > 0, Process.info(worker2, :message_queue_len))
      end)

      Process.exit(opener2, :kill)
      assert_receive {:DOWN, ^opener2_mon, :process, ^opener2, :killed}

      :sys.resume(worker2)

      assert {:error, %Error{reason: :closed}} = Task.await(connect_task)
      assert_receive {:DOWN, ^mon2, :process, ^worker2, :normal}
      assert :sys.get_state(endpoint).connections == []
      Sync.assert_no_children(sup)
      refute_receive {^tag, _}, 50
    end
  end

  describe "active modes and credit-based backpressure" do
    test "active: false and active: 0 do not pull socket until credit is granted" do
      for initial_active <- [false, 0] do
        {:ok, endpoint} = FakeTransport.start_link()
        tag = make_ref()

        {:ok, worker} =
          Syslog.start_link(
            transport: RecordingTransport,
            into: self(),
            tag: tag,
            active: initial_active,
            endpoint: {endpoint, self()}
          )

        refute_receive {:transport_setopts, _}, 50
        assert :ok = FakeTransport.peer_send(endpoint, <<"queued-in-transport", 0>>)
        refute_receive {^tag, _}, 50

        assert :ok = Syslog.setopts(worker, active: :once)
        assert_receive {:transport_setopts, [active: :once]}
        assert_receive {^tag, {:syslog, "queued-in-transport"}}
        refute_receive {:transport_setopts, _}, 50

        assert :ok = Syslog.stop(worker)
        assert_receive :transport_closed
        assert_receive {^tag, :closed}
      end
    end

    test "active: true delivers coalesced and subsequent chunks, re-arming active: :once" do
      {:ok, endpoint} = FakeTransport.start_link()
      tag = make_ref()

      {:ok, worker} =
        Syslog.start_link(
          transport: RecordingTransport,
          into: self(),
          tag: tag,
          active: true,
          endpoint: {endpoint, self()}
        )

      assert_receive {:transport_setopts, [active: :once]}

      assert :ok = FakeTransport.peer_send(endpoint, <<"one", 0, "two", 0>>)
      assert_receive {^tag, {:syslog, "one"}}
      assert_receive {^tag, {:syslog, "two"}}
      assert_receive {:transport_setopts, [active: :once]}

      assert :ok = FakeTransport.peer_send(endpoint, <<"three", 0>>)
      assert_receive {^tag, {:syslog, "three"}}
      assert_receive {:transport_setopts, [active: :once]}

      assert :ok = Syslog.stop(worker)
      assert_receive :transport_closed
      assert_receive {^tag, :closed}
    end

    test "active: n conserves credit, emits :passive at 0, and preserves FIFO across coalesced chunks" do
      {:ok, endpoint} = FakeTransport.start_link()
      tag = make_ref()

      {:ok, worker} =
        Syslog.start_link(
          transport: RecordingTransport,
          into: self(),
          tag: tag,
          active: 2,
          endpoint: {endpoint, self()}
        )

      assert_receive {:transport_setopts, [active: :once]}

      # Three entries arrive in a single chunk while credit is 2.
      assert :ok = FakeTransport.peer_send(endpoint, <<"e1", 0, "e2", 0, "e3", 0>>)
      assert_receive {^tag, {:syslog, "e1"}}
      assert_receive {^tag, {:syslog, "e2"}}
      assert_receive {^tag, :passive}
      refute_receive {^tag, {:syslog, "e3"}}, 50
      refute_receive {:transport_setopts, _}, 50

      # Granting 1 credit drains the buffered "e3" and emits :passive without pulling the socket.
      assert :ok = Syslog.setopts(worker, active: 1)
      assert_receive {^tag, {:syslog, "e3"}}
      assert_receive {^tag, :passive}
      refute_receive {:transport_setopts, _}, 50

      # Setting active: 0 immediately emits :passive without pulling the socket.
      assert :ok = Syslog.setopts(worker, active: 0)
      assert_receive {^tag, :passive}
      refute_receive {:transport_setopts, _}, 50

      # Granting 2 credits with an empty queue pulls the socket once.
      assert :ok = Syslog.setopts(worker, active: 2)
      assert_receive {:transport_setopts, [active: :once]}

      assert :ok = FakeTransport.peer_send(endpoint, <<"e4", 0>>)
      assert_receive {^tag, {:syslog, "e4"}}
      # Still 1 credit left and empty queue -> pulls socket again.
      assert_receive {:transport_setopts, [active: :once]}

      assert :ok = FakeTransport.peer_send(endpoint, <<"e5", 0>>)
      assert_receive {^tag, {:syslog, "e5"}}
      assert_receive {^tag, :passive}
      refute_receive {:transport_setopts, _}, 50

      assert :ok = Syslog.stop(worker)
      assert_receive :transport_closed
      assert_receive {^tag, :closed}
    end

    test "active: n adds to remaining integer credit without extra socket pulls" do
      {:ok, endpoint} = FakeTransport.start_link()
      tag = make_ref()

      {:ok, worker} =
        Syslog.start_link(
          transport: RecordingTransport,
          into: self(),
          tag: tag,
          active: 2,
          endpoint: {endpoint, self()}
        )

      assert_receive {:transport_setopts, [active: :once]}

      # Top up with 1 additional credit while 2 credits remain -> total 3 credits, no extra pull.
      assert :ok = Syslog.setopts(worker, active: 1)
      refute_receive {:transport_setopts, _}, 50

      # 4 entries arrive in one chunk -> delivers 3 before :passive, buffers 4th without pulling.
      assert :ok = FakeTransport.peer_send(endpoint, <<"e1", 0, "e2", 0, "e3", 0, "e4", 0>>)
      assert_receive {^tag, {:syslog, "e1"}}
      assert_receive {^tag, {:syslog, "e2"}}
      assert_receive {^tag, {:syslog, "e3"}}
      assert_receive {^tag, :passive}
      refute_receive {^tag, {:syslog, "e4"}}, 50
      refute_receive {:transport_setopts, _}, 50

      # Granting 1 credit drains the buffered "e4" without pulling.
      assert :ok = Syslog.setopts(worker, active: 1)
      assert_receive {^tag, {:syslog, "e4"}}
      assert_receive {^tag, :passive}
      refute_receive {:transport_setopts, _}, 50

      assert :ok = Syslog.stop(worker)
      assert_receive :transport_closed
      assert_receive {^tag, :closed}
    end

    test "handles partial null-delimited chunks and trailing partial bytes while passive" do
      {:ok, endpoint} = FakeTransport.start_link()
      tag = make_ref()

      {:ok, worker} =
        Syslog.start_link(
          transport: RecordingTransport,
          into: self(),
          tag: tag,
          active: :once,
          endpoint: {endpoint, self()}
        )

      assert_receive {:transport_setopts, [active: :once]}

      # Partial chunk with no NUL -> re-arms socket to collect rest of line.
      assert :ok = FakeTransport.peer_send(endpoint, <<"hel">>)
      refute_receive {^tag, _}, 50
      assert_receive {:transport_setopts, [active: :once]}

      # Completes first entry and carries partial start of second entry -> delivers first and stays passive.
      assert :ok = FakeTransport.peer_send(endpoint, <<"lo", 0, "wor">>)
      assert_receive {^tag, {:syslog, "hello"}}
      refute_receive {:transport_setopts, _}, 50

      # Next credit re-arms and completes the buffered second entry.
      assert :ok = Syslog.setopts(worker, active: :once)
      assert_receive {:transport_setopts, [active: :once]}
      assert :ok = FakeTransport.peer_send(endpoint, <<"ld", 0>>)
      assert_receive {^tag, {:syslog, "world"}}
      refute_receive {:transport_setopts, _}, 50

      assert :ok = Syslog.stop(worker)
      assert_receive :transport_closed
      assert_receive {^tag, :closed}
    end

    test "buffers incoming chunk arriving after switching to active: false without re-pulling" do
      {:ok, endpoint} = FakeTransport.start_link()
      tag = make_ref()

      {:ok, worker} =
        Syslog.start_link(
          transport: RecordingTransport,
          into: self(),
          tag: tag,
          active: :once,
          endpoint: {endpoint, self()}
        )

      assert_receive {:transport_setopts, [active: :once]}

      # Switch to passive while an active: :once read is already armed.
      assert :ok = Syslog.setopts(worker, active: false)
      assert :ok = FakeTransport.peer_send(endpoint, <<"buffered", 0>>)
      refute_receive {^tag, _}, 50
      refute_receive {:transport_setopts, _}, 50

      # Re-enabling active: :once delivers the buffered entry without re-pulling the socket.
      assert :ok = Syslog.setopts(worker, active: :once)
      assert_receive {^tag, {:syslog, "buffered"}}
      refute_receive {:transport_setopts, _}, 50

      assert :ok = Syslog.stop(worker)
      assert_receive :transport_closed
      assert_receive {^tag, :closed}
    end
  end

  describe "peer close, errors, explicit stop, and consumer crash" do
    test "peer close notifies consumer, closes socket, stops worker, and makes setopts/stop safe" do
      {:ok, endpoint} = FakeTransport.start_link()
      tag = make_ref()

      {:ok, worker} =
        Syslog.start_link(
          transport: RecordingTransport,
          into: self(),
          tag: tag,
          active: :once,
          endpoint: {endpoint, self()}
        )

      assert_receive {:transport_setopts, [active: :once]}
      mon = Process.monitor(worker)

      assert :ok = FakeTransport.peer_close(endpoint)
      assert_receive {^tag, :closed}
      assert_receive :transport_closed
      assert_receive {:DOWN, ^mon, :process, ^worker, :normal}
      assert :sys.get_state(endpoint).connections == []

      # No duplicate :closed notification and post-close operations behave cleanly.
      refute_receive {^tag, :closed}, 50
      assert {:error, %Error{reason: :closed}} = Syslog.setopts(worker, active: :once)
      assert :ok = Syslog.stop(worker)
    end

    test "oversized frame delivers :invalid_frame error, closes transport, and stops cleanly" do
      {:ok, endpoint} = FakeTransport.start_link(notify: self())
      tag = make_ref()

      {:ok, worker} =
        Syslog.start_link(
          transport: FakeTransport,
          into: self(),
          tag: tag,
          active: :once,
          max_frame_size: 4,
          endpoint: endpoint
        )

      assert_receive {:fake_transport_connected, sock_id}
      mon = Process.monitor(worker)

      assert :ok = FakeTransport.peer_send(endpoint, <<"12345", 0>>)
      assert_receive {^tag, {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}}}
      assert_receive {:fake_transport_closed, ^sock_id}
      assert_receive {:DOWN, ^mon, :process, ^worker, :normal}
      refute_receive {^tag, :closed}, 50
    end

    test "delivers valid prefix entries before error and close on a trailing oversized entry" do
      {:ok, endpoint} = FakeTransport.start_link(notify: self())
      tag = make_ref()

      {:ok, worker} =
        Syslog.start_link(
          transport: FakeTransport,
          into: self(),
          tag: tag,
          active: true,
          max_frame_size: 4,
          endpoint: endpoint
        )

      assert_receive {:fake_transport_connected, sock_id}
      mon = Process.monitor(worker)

      assert :ok = FakeTransport.peer_send(endpoint, <<"ok1", 0, "ok2", 0, "12345", 0>>)
      assert_receive {^tag, {:syslog, "ok1"}}
      assert_receive {^tag, {:syslog, "ok2"}}
      assert_receive {^tag, {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}}}
      assert_receive {:fake_transport_closed, ^sock_id}
      assert_receive {:DOWN, ^mon, :process, ^worker, :normal}
      refute_receive {^tag, :closed}, 50
    end

    test "consumer crash immediately closes transport and stops worker cleanly" do
      {:ok, sup} = start_supervised({DynamicSupervisor, strategy: :one_for_one})
      {:ok, endpoint} = FakeTransport.start_link(notify: self())

      consumer =
        spawn(fn ->
          receive do
            :crash -> exit(:boom)
          end
        end)

      {:ok, worker} =
        DynamicSupervisor.start_child(
          sup,
          {Syslog,
           transport: FakeTransport, into: consumer, tag: :log, active: :once, endpoint: endpoint}
        )

      assert_receive {:fake_transport_connected, sock_id}
      mon = Process.monitor(worker)

      send(consumer, :crash)

      assert_receive {:fake_transport_closed, ^sock_id}
      assert_receive {:DOWN, ^mon, :process, ^worker, :normal}
      Sync.assert_no_children(sup)
    end

    test "already-dead consumer at init triggers immediate cleanup" do
      {:ok, sup} = start_supervised({DynamicSupervisor, strategy: :one_for_one})
      {:ok, endpoint} = FakeTransport.start_link(notify: self())

      {dead_consumer, dead_mon} = spawn_monitor(fn -> :ok end)
      assert_receive {:DOWN, ^dead_mon, :process, ^dead_consumer, :normal}

      {:ok, worker} =
        DynamicSupervisor.start_child(
          sup,
          {Syslog,
           transport: FakeTransport,
           into: dead_consumer,
           tag: :log,
           active: :once,
           endpoint: endpoint}
        )

      assert_receive {:fake_transport_connected, sock_id}
      assert_receive {:fake_transport_closed, ^sock_id}

      worker_mon = Process.monitor(worker)
      assert_receive {:DOWN, ^worker_mon, :process, ^worker, _reason}
    end

    test "explicit stop before connect/attach does not emit spurious :closed" do
      tag = make_ref()

      {:ok, worker} =
        Syslog.start_link(
          transport: FakeTransport,
          into: self(),
          tag: tag,
          active: :once
        )

      assert :ok = Syslog.stop(worker)
      assert :ok = Syslog.stop(worker)
      refute_receive {^tag, :closed}, 50
    end

    test "supervisor shutdown closes transport and notifies consumer" do
      {:ok, sup} = DynamicSupervisor.start_link(strategy: :one_for_one)
      {:ok, endpoint} = FakeTransport.start_link(notify: self())
      tag = make_ref()

      {:ok, worker} =
        DynamicSupervisor.start_child(
          sup,
          {Syslog,
           transport: FakeTransport, into: self(), tag: tag, active: :once, endpoint: endpoint}
        )

      assert_receive {:fake_transport_connected, sock_id}
      mon = Process.monitor(worker)

      assert :ok = Supervisor.stop(sup, :normal)

      assert_receive {:fake_transport_closed, ^sock_id}
      assert_receive {^tag, :closed}
      assert_receive {:DOWN, ^mon, :process, ^worker, :shutdown}
    end

    test "forwards non-consumer :DOWN messages to transport.handle_msg/2" do
      {:ok, sup} = start_supervised({DynamicSupervisor, strategy: :one_for_one})
      tag = make_ref()

      sock_pid =
        spawn(fn ->
          receive do
            :die -> exit(:socket_died)
          end
        end)

      {:ok, worker} =
        DynamicSupervisor.start_child(
          sup,
          {Syslog,
           transport: ProcessBackedTransport,
           into: self(),
           tag: tag,
           active: :once,
           endpoint: {sock_pid, self()}}
        )

      mon = Process.monitor(worker)
      send(sock_pid, :die)

      assert_receive {^tag, :closed}
      assert_receive :process_transport_closed
      assert_receive {:DOWN, ^mon, :process, ^worker, :normal}
    end
  end

  describe "option and state validation" do
    test "rejects invalid init options" do
      Process.flag(:trap_exit, true)

      assert {:error, %Error{reason: :invalid_option, detail: {:transport, nil}}} =
               Syslog.start_link(into: self())

      assert {:error, %Error{reason: :invalid_option, detail: {:into, :not_a_pid}}} =
               Syslog.start_link(transport: FakeTransport, into: :not_a_pid)

      assert {:error, %Error{reason: :invalid_option, detail: {:opener, :not_a_pid}}} =
               Syslog.start_link(transport: FakeTransport, into: self(), opener: :not_a_pid)

      assert {:error, %Error{reason: :invalid_option, detail: {:into, nil}}} =
               Syslog.start_link(transport: FakeTransport, endpoint: self())

      assert {:error, %Error{reason: :invalid_option, detail: {:active, -1}}} =
               Syslog.start_link(transport: FakeTransport, into: self(), active: -1)

      assert {:error, %Error{reason: :invalid_option, detail: {:max_frame_size, -5}}} =
               Syslog.start_link(transport: FakeTransport, into: self(), max_frame_size: -5)
    end

    test "rejects setopts before connect/attach, invalid setopts, and double connect/attach" do
      {:ok, endpoint} = FakeTransport.start_link()

      {:ok, worker} =
        Syslog.start_link(
          transport: FakeTransport,
          into: self(),
          tag: :log,
          active: false
        )

      assert {:error, %Error{reason: :invalid_state, detail: :not_connected}} =
               Syslog.setopts(worker, active: :once)

      assert {:error, %Error{reason: :invalid_option, detail: {:socket, nil}}} =
               Syslog.attach(worker, nil)

      assert :ok = Syslog.connect(worker, endpoint)

      assert {:error, %Error{reason: :invalid_state, detail: :open}} =
               Syslog.connect(worker, endpoint)

      assert {:error, %Error{reason: :invalid_state, detail: :open}} =
               Syslog.attach(worker, :some_sock)

      assert {:error, %Error{reason: :invalid_option, detail: {:active, -1}}} =
               Syslog.setopts(worker, active: -1)

      assert {:error, %Error{reason: :invalid_option, detail: {:unknown, true}}} =
               Syslog.setopts(worker, active: :once, unknown: true)

      assert :ok = Syslog.setopts(worker, [])
      assert :ok = Syslog.stop(worker)
    end

    test "closes socket and stops cleanly if arming fails during connect or setopts" do
      {:ok, endpoint} = FakeTransport.start_link(notify: self())
      {:ok, sup} = start_supervised({DynamicSupervisor, strategy: :one_for_one})

      {:ok, worker1} =
        DynamicSupervisor.start_child(
          sup,
          {Syslog, transport: FailArmTransport, into: self(), tag: :t1, active: :once}
        )

      mon1 = Process.monitor(worker1)

      assert {:error, %Error{reason: :transport_error, detail: :econnreset}} =
               Syslog.connect(worker1, {endpoint, self()})

      assert_receive :fail_arm_closed
      assert_receive {:DOWN, ^mon1, :process, ^worker1, :normal}
      refute_receive {:t1, _}, 50

      # Failure during a later setopts notifies consumer, closes socket, and stops worker.
      {:ok, counter} = Agent.start_link(fn -> 0 end)
      {:ok, endpoint2} = FakeTransport.start_link(notify: self())

      {:ok, worker2} =
        DynamicSupervisor.start_child(
          sup,
          {Syslog,
           transport: FailAfterFirstArmTransport,
           into: self(),
           tag: :t2,
           active: :once,
           endpoint: {endpoint2, counter}}
        )

      assert_receive {:fake_transport_connected, sock2_id}
      mon2 = Process.monitor(worker2)

      assert :ok = FakeTransport.peer_send(endpoint2, <<"first", 0>>)
      assert_receive {:t2, {:syslog, "first"}}

      assert {:error, %Error{reason: :transport_error, detail: :epipe}} =
               Syslog.setopts(worker2, active: :once)

      assert_receive {:t2, {:error, %Error{reason: :transport_error, detail: :epipe}}}
      assert_receive {:fake_transport_closed, ^sock2_id}
      assert_receive {:DOWN, ^mon2, :process, ^worker2, :normal}
    end
  end
end
