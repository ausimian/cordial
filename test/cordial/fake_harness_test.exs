defmodule Cordial.FakeHarnessTest do
  use ExUnit.Case, async: true

  alias Cordial.Test.{FakeDevicePeer, FakeTransport, Sync, TupleCodec}

  describe "FakeTransport connect, send, and close" do
    test "connects in passive mode, exchanges binary/iolist/tuple payloads FIFO, and closes idempotently" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock} = FakeTransport.connect(endpoint, :infinity)

      assert sock.tls? == false
      assert :ok = FakeTransport.send(sock, "hello", :infinity)
      assert :ok = FakeTransport.send(sock, ["wor", ?l, <<"d">>], :infinity)
      {:ok, frame} = TupleCodec.encode(%{"Request" => "QueryType"})
      assert :ok = FakeTransport.send(sock, frame, :infinity)

      assert {:ok, "hello"} = FakeTransport.peer_take_sent(sock)
      assert {:ok, "world"} = FakeTransport.peer_take_sent(sock)
      assert {:ok, ^frame} = FakeTransport.peer_take_sent(sock)
      assert :empty = FakeTransport.peer_take_sent(sock)

      assert {:error, :timeout} = FakeTransport.peer_recv(sock, 0)
      assert {:error, :timeout} = FakeTransport.peer_recv(sock, 10)

      recv_task = Task.async(fn -> FakeTransport.peer_recv(sock, :infinity) end)
      wait_until(fn -> :sys.get_state(endpoint).pending_peer_recv != nil end)
      assert :ok = FakeTransport.send(sock, "async-frame", :infinity)
      assert {:ok, "async-frame"} = Task.await(recv_task)

      close_task = Task.async(fn -> FakeTransport.peer_recv(sock, :infinity) end)
      wait_until(fn -> :sys.get_state(endpoint).pending_peer_recv != nil end)
      assert :ok = FakeTransport.close(sock)
      assert {:error, :closed} = Task.await(close_task)

      assert :ok = FakeTransport.close(sock)
      assert {:error, :closed} = FakeTransport.send(sock, "after close", :infinity)
      assert {:error, :closed} = FakeTransport.recv(sock, 0, 50)
      assert {:error, :closed} = FakeTransport.setopts(sock, active: :once)
      assert {:error, :closed} = FakeTransport.upgrade_tls(sock, :creds, :infinity)
    end

    test "returns configured connect errors and rejects invalid endpoints or payloads" do
      {:ok, endpoint} = FakeTransport.start_link(connect_result: {:error, :econnrefused})
      assert {:error, :econnrefused} = FakeTransport.connect(endpoint, :infinity)

      assert :ok = FakeTransport.set_connect_result(endpoint, :ok)
      assert {:ok, sock} = FakeTransport.connect(endpoint, :infinity)
      assert {:error, :einval} = FakeTransport.send(sock, [:not_an_iolist], :infinity)
      assert {:error, {:invalid_endpoint, :bad}} = FakeTransport.connect(:bad, :infinity)
      assert :ok = FakeTransport.close(sock)
    end

    test "returns idempotent :ok on close/1 and structured errors when the endpoint has stopped" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock} = FakeTransport.connect(endpoint, :infinity)
      :ok = GenServer.stop(endpoint)

      assert :ok = FakeTransport.close(sock)
      assert :ok = FakeTransport.close(sock)
      assert {:error, :closed} = FakeTransport.connect(endpoint, :infinity)
      assert {:error, :closed} = FakeTransport.send(sock, "after stop", :infinity)
      assert {:error, :closed} = FakeTransport.recv(sock, 0, 50)
      assert {:error, :closed} = FakeTransport.setopts(sock, active: :once)
      assert {:error, :closed} = FakeTransport.controlling_process(sock, self())
      assert {:error, :closed} = FakeTransport.upgrade_tls(sock, :creds, :infinity)

      assert :closed = FakeTransport.attach_peer(endpoint)
      assert :ok = FakeTransport.peer_close(sock)
      assert :ok = FakeTransport.peer_close(endpoint)
      assert {:error, :closed} = FakeTransport.peer_take_sent(sock)
      assert {:error, :closed} = FakeTransport.peer_take_sent(endpoint)
      assert {:error, :closed} = FakeTransport.peer_take_sent_socket(sock)
      assert {:error, :closed} = FakeTransport.peer_take_sent_socket(endpoint)
      assert {:error, :closed} = FakeTransport.peer_take_sent_any(endpoint)
      assert {:error, :closed} = FakeTransport.peer_recv(sock, 50)
      assert {:error, :closed} = FakeTransport.peer_recv(endpoint, 50)
      assert {:error, :closed} = FakeTransport.peer_recv_socket(sock, 50)
      assert {:error, :closed} = FakeTransport.peer_recv_socket(endpoint, 50)
      assert {:error, :closed} = FakeTransport.peer_recv_any(endpoint, 50)
      assert {:error, :closed} = FakeTransport.peer_send(sock, "data")
      assert {:error, :closed} = FakeTransport.peer_send(endpoint, "data")
      assert {:error, :closed} = FakeTransport.peer_send_any(endpoint, "data")
      assert {:error, :closed} = FakeTransport.peer_error(sock, :econnreset)
      assert {:error, :closed} = FakeTransport.peer_error(endpoint, :econnreset)
      assert {:error, :closed} = FakeTransport.set_tls_result(sock, :ok)
      assert {:error, :closed} = FakeTransport.set_tls_result(endpoint, :ok)
      assert {:error, :closed} = FakeTransport.set_connect_result(endpoint, :ok)
    end

    test "returns {:error, :closed} when the endpoint stops while recv/3 or peer_recv/2 is pending" do
      for stop_reason <- [:normal, :shutdown, {:shutdown, :teardown}] do
        {:ok, endpoint} = GenServer.start(FakeTransport, [])
        {:ok, sock} = FakeTransport.connect(endpoint, :infinity)

        recv_task = Task.async(fn -> FakeTransport.recv(sock, 0, :infinity) end)

        wait_until(fn ->
          match?([%{pending_recv: r}] when r != nil, :sys.get_state(endpoint).connections)
        end)

        :ok = GenServer.stop(endpoint, stop_reason)
        assert {:error, :closed} = Task.await(recv_task)
      end

      {:ok, endpoint} = GenServer.start(FakeTransport, [])
      {:ok, sock} = FakeTransport.connect(endpoint, :infinity)

      peer_task = Task.async(fn -> FakeTransport.peer_recv(sock, :infinity) end)
      wait_until(fn -> :sys.get_state(endpoint).pending_peer_recv != nil end)

      ref = Process.monitor(endpoint)
      Process.exit(endpoint, :kill)
      assert_receive {:DOWN, ^ref, :process, ^endpoint, :killed}
      assert {:error, :closed} = Task.await(peer_task)
    end
  end

  describe "FakeTransport passive recv/3" do
    test "recv/3 with length 0 returns buffered bytes or blocks until data arrives" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock} = FakeTransport.connect(endpoint, :infinity)

      assert :ok = FakeTransport.peer_send(sock, "ab")
      assert :ok = FakeTransport.peer_send(sock, "cd")
      assert {:ok, "abcd"} = FakeTransport.recv(sock, 0, 100)
      assert {:error, :timeout} = FakeTransport.recv(sock, 0, 0)
      assert {:error, :timeout} = FakeTransport.recv(sock, 0, 15)

      recv_task = Task.async(fn -> FakeTransport.recv(sock, 0, :infinity) end)

      wait_until(fn ->
        match?([%{pending_recv: r}] when r != nil, :sys.get_state(endpoint).connections)
      end)

      assert :ok = FakeTransport.peer_send(sock, "late")
      assert {:ok, "late"} = Task.await(recv_task)
    end

    test "recv/3 with length > 0 reassembles across chunks and never returns a truncated read on close" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock} = FakeTransport.connect(endpoint, :infinity)

      assert :ok = FakeTransport.peer_send(sock, "hel")
      assert :ok = FakeTransport.peer_send(sock, "lo world")

      assert {:ok, "hello"} = FakeTransport.recv(sock, 5, 100)
      assert {:ok, " world"} = FakeTransport.recv(sock, 0, 100)

      # Partial bytes followed by peer close must return {:error, :closed}, never {:ok, "ab"}
      assert :ok = FakeTransport.peer_send(sock, "ab")
      assert :ok = FakeTransport.peer_close(sock)
      assert {:error, :closed} = FakeTransport.recv(sock, 4, 100)
    end

    test "recv/3 unblocks with {:error, :closed} or {:error, reason} on peer failure and rejects active sockets" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock} = FakeTransport.connect(endpoint, :infinity)

      task =
        Task.async(fn ->
          FakeTransport.recv(sock, 4, :infinity)
        end)

      wait_until(fn ->
        match?([%{pending_recv: r}] when r != nil, :sys.get_state(endpoint).connections)
      end)

      assert :ok = FakeTransport.peer_send(sock, "xy")
      assert :ok = FakeTransport.peer_error(sock, :econnreset)
      assert {:error, :econnreset} = Task.await(task)

      {:ok, sock2} = FakeTransport.connect(endpoint, :infinity)
      assert :ok = FakeTransport.setopts(sock2, active: :once)
      assert {:error, :einval} = FakeTransport.recv(sock2, 0, 50)
      assert :ok = FakeTransport.close(sock2)
    end
  end

  describe "FakeTransport active delivery, controlling_process/2, and handle_msg/2" do
    test "active: :once delivers one queued chunk at a time and resets to passive" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock} = FakeTransport.connect(endpoint, :infinity)

      assert :ok = FakeTransport.peer_send(sock, "first")
      assert :ok = FakeTransport.peer_send(sock, "second")
      refute_receive _

      assert :ok = FakeTransport.setopts(sock, active: :once)
      assert_receive msg1
      assert {:data, "first"} = FakeTransport.handle_msg(msg1, sock)
      refute_receive _

      assert :ok = FakeTransport.setopts(sock, active: :once)
      assert_receive msg2
      assert {:data, "second"} = FakeTransport.handle_msg(msg2, sock)

      assert :ok = FakeTransport.peer_close(sock)
      refute_receive _

      assert :ok = FakeTransport.setopts(sock, active: :once)
      assert_receive close_msg
      assert :closed = FakeTransport.handle_msg(close_msg, sock)
    end

    test "active: true flushes buffered data and streams subsequent events, while handle_msg/2 ignores foreign messages" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock1} = FakeTransport.connect(endpoint, :infinity)
      {:ok, sock2} = FakeTransport.connect(endpoint, :infinity)

      assert :ok = FakeTransport.peer_send(sock1, "one")
      assert :ok = FakeTransport.setopts(sock1, active: true)
      assert :ok = FakeTransport.peer_send(sock1, "two")
      assert :ok = FakeTransport.peer_error(sock1, :etimedout)

      assert_receive msg1
      assert {:data, "one"} = FakeTransport.handle_msg(msg1, sock1)
      assert :ignore = FakeTransport.handle_msg(msg1, sock2)
      assert :ignore = FakeTransport.handle_msg(:unrelated, sock1)

      assert_receive msg2
      assert {:data, "two"} = FakeTransport.handle_msg(msg2, sock1)

      assert_receive err_msg
      assert {:error, :etimedout} = FakeTransport.handle_msg(err_msg, sock1)

      assert {:error, {:invalid_option, {:active, 5}}} = FakeTransport.setopts(sock2, active: 5)
      assert :ok = FakeTransport.close(sock2)
    end

    test "controlling_process/2 transfers active delivery and rejects non-owners" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock} = FakeTransport.connect(endpoint, :infinity)
      parent = self()

      new_owner =
        spawn_link(fn ->
          send(parent, {:non_owner_transfer, FakeTransport.controlling_process(sock, self())})

          receive do
            :ready ->
              assert_receive msg
              send(parent, {:received, FakeTransport.handle_msg(msg, sock)})
          end
        end)

      assert_receive {:non_owner_transfer, {:error, :not_owner}}
      assert :ok = FakeTransport.controlling_process(sock, new_owner)
      send(new_owner, :ready)

      assert :ok = FakeTransport.setopts(sock, active: :once)
      assert :ok = FakeTransport.peer_send(sock, "for new owner")

      assert_receive {:received, {:data, "for new owner"}}
      refute_receive _
    end

    test "controlling_process/2 forwards already-delivered active: :once events to the new owner" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock} = FakeTransport.connect(endpoint, :infinity)
      parent = self()

      # Deliver one active: :once event into the old owner's mailbox and buffer a second frame
      assert :ok = FakeTransport.setopts(sock, active: :once)
      assert :ok = FakeTransport.peer_send(sock, "first")
      assert :ok = FakeTransport.peer_send(sock, "second")

      new_owner =
        spawn_link(fn ->
          receive do
            :ready ->
              assert_receive msg1
              send(parent, {:first, FakeTransport.handle_msg(msg1, sock)})
              assert :ok = FakeTransport.setopts(sock, active: :once)
              assert_receive msg2
              send(parent, {:second, FakeTransport.handle_msg(msg2, sock)})
          end
        end)

      assert :ok = FakeTransport.controlling_process(sock, new_owner)
      send(new_owner, :ready)

      assert_receive {:first, {:data, "first"}}
      assert_receive {:second, {:data, "second"}}
      refute_receive _
    end

    test "controlling_process/2 preserves FIFO order for active: true, isolates other sockets/TLS generations, and is a no-op for self" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock1} = FakeTransport.connect(endpoint, :infinity)
      {:ok, sock2} = FakeTransport.connect(endpoint, :infinity)
      parent = self()

      # Self-transfer leaves queued socket events at their original mailbox position
      assert :ok = FakeTransport.setopts(sock1, active: true)
      assert :ok = FakeTransport.peer_send(sock1, "before-self-transfer")
      send(self(), :unrelated)
      assert :ok = FakeTransport.controlling_process(sock1, self())

      receive do
        first_msg ->
          assert {:data, "before-self-transfer"} = FakeTransport.handle_msg(first_msg, sock1)
      after
        100 -> flunk("expected socket message to remain ahead of :unrelated")
      end

      # Queue two events on sock1 and an event on sock2 before transferring sock1
      assert :ok = FakeTransport.peer_send(sock1, "one")
      assert :ok = FakeTransport.peer_send(sock1, "two")
      assert :ok = FakeTransport.setopts(sock2, active: true)
      assert :ok = FakeTransport.peer_send(sock2, "other-socket")

      new_owner =
        spawn_link(fn ->
          receive do
            :ready ->
              assert_receive m1
              assert_receive m2
              assert_receive m3

              send(
                parent,
                {:received,
                 [
                   FakeTransport.handle_msg(m1, sock1),
                   FakeTransport.handle_msg(m2, sock1),
                   FakeTransport.handle_msg(m3, sock1)
                 ]}
              )
          end
        end)

      assert :ok = FakeTransport.controlling_process(sock1, new_owner)
      assert :ok = FakeTransport.peer_send(sock1, "three")
      send(new_owner, :ready)

      assert_receive {:received, [{:data, "one"}, {:data, "two"}, {:data, "three"}]}
      assert_receive :unrelated
      assert_receive sock2_msg
      assert {:data, "other-socket"} = FakeTransport.handle_msg(sock2_msg, sock2)
      refute_receive _

      # Stale plaintext events are not forwarded when transferring an upgraded TLS socket
      {:ok, plain} = FakeTransport.connect(endpoint, :infinity)
      assert :ok = FakeTransport.setopts(plain, active: true)
      assert :ok = FakeTransport.peer_send(plain, "stale-plain")
      assert {:ok, tls} = FakeTransport.upgrade_tls(plain, :creds, :infinity)
      assert :ok = FakeTransport.peer_send(tls, "tls-data")

      tls_owner =
        spawn_link(fn ->
          receive do
            :ready ->
              assert_receive m
              send(parent, {:tls_received, FakeTransport.handle_msg(m, tls)})
              refute_receive _, 0
              send(parent, :tls_owner_clean)
          end
        end)

      assert :ok = FakeTransport.controlling_process(tls, tls_owner)
      send(tls_owner, :ready)

      assert_receive {:tls_received, {:data, "tls-data"}}
      assert_receive :tls_owner_clean
      assert_receive stale_plain_msg
      assert {:data, "stale-plain"} = FakeTransport.handle_msg(stale_plain_msg, plain)
      refute_receive _
    end
  end

  describe "FakeTransport upgrade_tls/2 and peer monitoring" do
    test "upgrade_tls/2 invalidates the plaintext handle and isolates handle_msg/2" do
      {:ok, endpoint} = FakeTransport.start_link(notify: self())
      {:ok, plain} = FakeTransport.connect(endpoint, :infinity)
      assert_receive {:fake_transport_connected, _id}

      assert :ok = FakeTransport.setopts(plain, active: :once)
      assert :ok = FakeTransport.peer_send(plain, "plaintext-before-upgrade")
      assert_receive plain_msg

      assert {:ok, tls} = FakeTransport.upgrade_tls(plain, %{pair_record: :opaque}, :infinity)
      assert tls.tls? == true
      assert_receive {:fake_transport_tls_upgraded, _, %{pair_record: :opaque}}

      # Stale plaintext handle is rejected and stale plaintext mailbox messages are ignored
      assert {:error, :stale_socket} = FakeTransport.send(plain, "leak", :infinity)
      assert {:error, :stale_socket} = FakeTransport.setopts(plain, active: :once)
      assert :ok = FakeTransport.close(plain)
      assert :ignore = FakeTransport.handle_msg(plain_msg, tls)

      assert {:error, :already_tls} =
               FakeTransport.upgrade_tls(tls, %{pair_record: :opaque}, :infinity)

      assert :ok = FakeTransport.setopts(tls, active: :once)
      assert :ok = FakeTransport.peer_send(tls, "encrypted")
      assert_receive tls_msg
      assert {:data, "encrypted"} = FakeTransport.handle_msg(tls_msg, tls)
      assert :ignore = FakeTransport.handle_msg(tls_msg, plain)
    end

    test "upgrade_tls/2 fails cleanly when configured and closes the connection" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock} = FakeTransport.connect(endpoint, :infinity)

      assert :ok = FakeTransport.set_tls_result(endpoint, {:error, :handshake_failure})
      assert {:error, :handshake_failure} = FakeTransport.upgrade_tls(sock, :creds, :infinity)
      assert {:error, :closed} = FakeTransport.send(sock, "after failed tls", :infinity)
    end

    test "upgrade_tls/2 rejects while a passive plaintext recv/3 is pending" do
      {:ok, endpoint} = FakeTransport.start_link(notify: self())
      {:ok, plain} = FakeTransport.connect(endpoint, :infinity)
      assert_receive {:fake_transport_connected, _id}

      recv_task = Task.async(fn -> FakeTransport.recv(plain, 0, :infinity) end)

      wait_until(fn ->
        match?([%{pending_recv: r}] when r != nil, :sys.get_state(endpoint).connections)
      end)

      assert {:error, :einval} = FakeTransport.upgrade_tls(plain, :creds, :infinity)
      refute_receive {:fake_transport_tls_upgraded, _, _}

      # Pending plaintext read still completes with plaintext data
      assert :ok = FakeTransport.peer_send(plain, "plaintext")
      assert {:ok, "plaintext"} = Task.await(recv_task)

      # Once no read is pending, upgrade succeeds and the TLS handle can be armed
      assert {:ok, tls} = FakeTransport.upgrade_tls(plain, :creds, :infinity)
      assert tls.tls? == true
      assert_receive {:fake_transport_tls_upgraded, _, :creds}

      assert :ok = FakeTransport.setopts(tls, active: :once)
      assert :ok = FakeTransport.peer_send(tls, "encrypted")
      assert_receive tls_msg
      assert {:data, "encrypted"} = FakeTransport.handle_msg(tls_msg, tls)
    end

    test "upgrade_tls/2 with a configured TLS error rejects with :einval instead of closing while recv/3 is pending" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, plain} = FakeTransport.connect(endpoint, :infinity)
      assert :ok = FakeTransport.set_tls_result(plain, {:error, :handshake_failure})

      recv_task = Task.async(fn -> FakeTransport.recv(plain, 0, :infinity) end)

      wait_until(fn ->
        match?([%{pending_recv: r}] when r != nil, :sys.get_state(endpoint).connections)
      end)

      assert {:error, :einval} = FakeTransport.upgrade_tls(plain, :creds, :infinity)
      assert :ok = FakeTransport.peer_send(plain, "still-open")
      assert {:ok, "still-open"} = Task.await(recv_task)

      assert {:error, :handshake_failure} = FakeTransport.upgrade_tls(plain, :creds, :infinity)
      assert {:error, :closed} = FakeTransport.send(plain, "after failed tls", :infinity)
    end

    test "attached peer exit automatically closes active sockets and prevents new connects" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock} = FakeTransport.connect(endpoint, :infinity)
      assert :ok = FakeTransport.setopts(sock, active: :once)

      parent = self()

      peer =
        spawn(fn ->
          send(parent, {:attached, FakeTransport.attach_peer(endpoint)})

          receive do
            :exit_now -> :ok
          end
        end)

      assert_receive {:attached, :ok}
      assert :already_attached = FakeTransport.attach_peer(endpoint)

      send(peer, :exit_now)
      assert_receive close_msg
      assert :closed = FakeTransport.handle_msg(close_msg, sock)
      assert {:error, :closed} = FakeTransport.connect(endpoint, :infinity)
    end

    test "peer_recv wakes on per-socket peer_close (including pre-connect waits), peer_error, and failed TLS upgrade" do
      {:ok, endpoint} = FakeTransport.start_link()

      pre_connect_task = Task.async(fn -> FakeTransport.peer_recv(endpoint, :infinity) end)
      wait_until(fn -> :sys.get_state(endpoint).pending_peer_recv != nil end)
      {:ok, sock0} = FakeTransport.connect(endpoint, :infinity)
      assert :ok = FakeTransport.peer_close(sock0)
      assert {:error, :closed} = Task.await(pre_connect_task)

      {:ok, sock1} = FakeTransport.connect(endpoint, :infinity)
      task1 = Task.async(fn -> FakeTransport.peer_recv(sock1, :infinity) end)
      wait_until(fn -> :sys.get_state(endpoint).pending_peer_recv != nil end)
      assert :ok = FakeTransport.peer_close(sock1)
      assert {:error, :closed} = Task.await(task1)

      {:ok, sock2} = FakeTransport.connect(endpoint, :infinity)
      task2 = Task.async(fn -> FakeTransport.peer_recv(sock2, :infinity) end)
      wait_until(fn -> :sys.get_state(endpoint).pending_peer_recv != nil end)
      assert :ok = FakeTransport.peer_error(sock2, :econnreset)
      assert {:error, :closed} = Task.await(task2)

      {:ok, sock3} = FakeTransport.connect(endpoint, :infinity)
      assert :ok = FakeTransport.set_tls_result(sock3, {:error, :bad_cert})
      task3 = Task.async(fn -> FakeTransport.peer_recv(sock3, :infinity) end)
      wait_until(fn -> :sys.get_state(endpoint).pending_peer_recv != nil end)
      assert {:error, :bad_cert} = FakeTransport.upgrade_tls(sock3, :creds, :infinity)
      assert {:error, :closed} = Task.await(task3)
    end

    test "endpoint peer_recv stays bound to the first connection across concurrent sockets" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock1} = FakeTransport.connect(endpoint, :infinity)
      {:ok, sock2} = FakeTransport.connect(endpoint, :infinity)

      waiter = Task.async(fn -> FakeTransport.peer_recv(endpoint, :infinity) end)
      wait_until(fn -> :sys.get_state(endpoint).pending_peer_recv != nil end)

      assert :ok = FakeTransport.send(sock2, "from-second", :infinity)
      assert :ok = FakeTransport.send(sock1, "from-first", :infinity)

      assert {:ok, "from-first"} = Task.await(waiter)
      assert {:ok, "from-second"} = FakeTransport.peer_take_sent(sock2)
    end

    test "peer_take_sent_any and peer_recv_any service any socket and wait while another remains open" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock1} = FakeTransport.connect(endpoint, :infinity)
      {:ok, sock2} = FakeTransport.connect(endpoint, :infinity)

      assert :empty = FakeTransport.peer_take_sent_any(endpoint)
      assert :ok = FakeTransport.send(sock2, "only-second", :infinity)

      # First-socket helper still inspects sock1 while *_any pops from sock2
      assert :empty = FakeTransport.peer_take_sent(endpoint)
      assert {:ok, ^sock2, "only-second"} = FakeTransport.peer_take_sent_any(endpoint)
      assert :empty = FakeTransport.peer_take_sent_any(endpoint)

      # Blocking peer_recv_any stays parked when sock1 closes if sock2 is still open
      waiter = Task.async(fn -> FakeTransport.peer_recv_any(endpoint, :infinity) end)
      wait_until(fn -> :sys.get_state(endpoint).pending_peer_recv != nil end)

      assert :ok = FakeTransport.close(sock1)
      assert :ok = FakeTransport.send(sock2, "after-sock1-close", :infinity)
      assert {:ok, ^sock2, "after-sock1-close"} = Task.await(waiter)

      # Closing the last remaining socket wakes peer_recv_any with {:error, :closed}
      close_waiter = Task.async(fn -> FakeTransport.peer_recv_any(endpoint, :infinity) end)
      wait_until(fn -> :sys.get_state(endpoint).pending_peer_recv != nil end)

      assert :ok = FakeTransport.close(sock2)
      assert {:error, :closed} = Task.await(close_waiter)
    end

    test "peer_take_sent_any and peer_recv_any skip peer-closed and peer-errored passive sockets" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock1} = FakeTransport.connect(endpoint, :infinity)
      {:ok, sock2} = FakeTransport.connect(endpoint, :infinity)
      {:ok, sock3} = FakeTransport.connect(endpoint, :infinity)
      {:ok, sock4} = FakeTransport.connect(endpoint, :infinity)

      assert :ok = FakeTransport.send(sock1, "closed-req", :infinity)
      assert :ok = FakeTransport.peer_close(sock1)

      assert :ok = FakeTransport.send(sock2, "errored-req", :infinity)
      assert :ok = FakeTransport.peer_error(sock2, :econnreset)

      assert :ok = FakeTransport.send(sock3, "nil-errored-req", :infinity)
      assert :ok = FakeTransport.peer_error(sock3, nil)

      assert :ok = FakeTransport.send(sock4, "open-req-1", :infinity)

      # Polling skips peer-closed and peer-errored passive sockets
      assert {:ok, ^sock4, "open-req-1"} = FakeTransport.peer_take_sent_any(endpoint)
      assert :empty = FakeTransport.peer_take_sent_any(endpoint)

      # Blocking receive also skips closed/errored sockets and pops buffered open frames
      assert :ok = FakeTransport.send(sock4, "open-req-2", :infinity)
      assert {:ok, ^sock4, "open-req-2"} = FakeTransport.peer_recv_any(endpoint, 100)

      # With open sibling empty, peer_recv_any times out or parks instead of selecting stale outboxes
      assert {:error, :timeout} = FakeTransport.peer_recv_any(endpoint, 0)

      waiter = Task.async(fn -> FakeTransport.peer_recv_any(endpoint, :infinity) end)
      wait_until(fn -> :sys.get_state(endpoint).pending_peer_recv != nil end)
      assert :ok = FakeTransport.send(sock4, "after-park", :infinity)
      assert {:ok, ^sock4, "after-park"} = Task.await(waiter)

      # Once the last open socket is closed, only peer-closed/errored passive sockets remain
      assert :ok = FakeTransport.close(sock4)
      assert :empty = FakeTransport.peer_take_sent_any(endpoint)
      assert {:error, :closed} = FakeTransport.peer_recv_any(endpoint, 0)
      assert {:error, :closed} = FakeTransport.peer_recv_any(endpoint, 50)

      # Direct socket inspection and passive client terminal delivery stay intact
      assert {:ok, "closed-req"} = FakeTransport.peer_take_sent(sock1)
      assert {:ok, "errored-req"} = FakeTransport.peer_take_sent(sock2)
      assert {:ok, "nil-errored-req"} = FakeTransport.peer_take_sent(sock3)
      assert {:error, :closed} = FakeTransport.recv(sock1, 0, 50)
      assert {:error, :econnreset} = FakeTransport.recv(sock2, 0, 50)
      assert {:error, nil} = FakeTransport.recv(sock3, 0, 50)
    end

    test "peer_recv_any stays parked across passive sibling peer_close/peer_error until last open socket ends" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock1} = FakeTransport.connect(endpoint, :infinity)
      {:ok, sock2} = FakeTransport.connect(endpoint, :infinity)

      waiter1 = Task.async(fn -> FakeTransport.peer_recv_any(endpoint, :infinity) end)
      wait_until(fn -> :sys.get_state(endpoint).pending_peer_recv != nil end)

      assert :ok = FakeTransport.peer_close(sock1)
      assert :ok = FakeTransport.send(sock2, "from-open-sibling", :infinity)
      assert {:ok, ^sock2, "from-open-sibling"} = Task.await(waiter1)

      waiter2 = Task.async(fn -> FakeTransport.peer_recv_any(endpoint, :infinity) end)
      wait_until(fn -> :sys.get_state(endpoint).pending_peer_recv != nil end)

      assert :ok = FakeTransport.peer_error(sock2, :econnreset)
      assert {:error, :closed} = Task.await(waiter2)
    end

    test "peer_send_any skips peer-closed and peer-errored passive sockets and handles empty/closed endpoints" do
      {:ok, endpoint} = FakeTransport.start_link()

      # No connection yet and invalid payload checks
      assert {:error, :no_connection} = FakeTransport.peer_send_any(endpoint, "early")
      assert {:error, :einval} = FakeTransport.peer_send_any(endpoint, [:not_an_iolist])

      {:ok, closed_sock} = FakeTransport.connect(endpoint, :infinity)
      {:ok, errored_sock} = FakeTransport.connect(endpoint, :infinity)
      {:ok, nil_errored_sock} = FakeTransport.connect(endpoint, :infinity)
      {:ok, open_sock} = FakeTransport.connect(endpoint, :infinity)

      assert :ok = FakeTransport.peer_close(closed_sock)
      assert :ok = FakeTransport.peer_error(errored_sock, :econnreset)
      assert :ok = FakeTransport.peer_error(nil_errored_sock, nil)

      # :first helper still targets closed_sock while peer_send_any routes to open_sock
      assert {:error, :closed} = FakeTransport.peer_send(endpoint, "to-first")
      assert :ok = FakeTransport.peer_send_any(endpoint, ["he", ?l, "lo"])
      assert {:ok, "hello"} = FakeTransport.recv(open_sock, 0, 50)

      # peer_send_any wakes a pending passive recv on the open sibling
      recv_task = Task.async(fn -> FakeTransport.recv(open_sock, 0, :infinity) end)

      wait_until(fn ->
        Enum.any?(:sys.get_state(endpoint).connections, fn conn ->
          conn.id == open_sock.id and conn.pending_recv != nil
        end)
      end)

      assert :ok = FakeTransport.peer_send_any(endpoint, {:tuple_frame, :unsolicited})
      assert {:ok, {:tuple_frame, :unsolicited}} = Task.await(recv_task)

      # Once the last open socket closes, only peer-closed/errored passive sockets remain
      assert :ok = FakeTransport.close(open_sock)
      assert {:error, :closed} = FakeTransport.peer_send_any(endpoint, "no-open-sibling")

      # Passive terminal deliveries on earlier sockets stay intact
      assert {:error, :closed} = FakeTransport.recv(closed_sock, 0, 50)
      assert {:error, :econnreset} = FakeTransport.recv(errored_sock, 0, 50)
      assert {:error, nil} = FakeTransport.recv(nil_errored_sock, 0, 50)

      # With all connections drained and peer still open, returns :no_connection again
      assert {:error, :no_connection} = FakeTransport.peer_send_any(endpoint, "drained")

      # Endpoint-wide peer_close returns :closed even when connections is empty
      assert :ok = FakeTransport.peer_close(endpoint)
      assert {:error, :closed} = FakeTransport.peer_send_any(endpoint, "peer-closed")

      # Single passive peer-errored socket returns {:error, :closed} on peer_send_any
      # while preserving {:error, reason} on peer_send/2
      {:ok, endpoint2} = FakeTransport.start_link()
      {:ok, only_errored} = FakeTransport.connect(endpoint2, :infinity)
      assert :ok = FakeTransport.peer_error(only_errored, :econnreset)
      assert {:error, :econnreset} = FakeTransport.peer_send(endpoint2, "first")
      assert {:error, :closed} = FakeTransport.peer_send_any(endpoint2, "any")
      assert {:error, :econnreset} = FakeTransport.recv(only_errored, 0, 50)
    end

    test "peer_take_sent_any and peer_recv_any dequeue buffered frames in cross-socket FIFO order" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock1} = FakeTransport.connect(endpoint, :infinity)
      {:ok, sock2} = FakeTransport.connect(endpoint, :infinity)

      # Interleaved sends starting with sock2 must dequeue oldest-first in polling mode
      assert :ok = FakeTransport.send(sock2, "s2-1", :infinity)
      assert :ok = FakeTransport.send(sock1, "s1-1", :infinity)
      assert :ok = FakeTransport.send(sock2, "s2-2", :infinity)
      assert :ok = FakeTransport.send(sock1, "s1-2", :infinity)

      assert {:ok, ^sock2, "s2-1"} = FakeTransport.peer_take_sent_any(endpoint)
      assert {:ok, ^sock1, "s1-1"} = FakeTransport.peer_take_sent_any(endpoint)
      assert {:ok, ^sock2, "s2-2"} = FakeTransport.peer_take_sent_any(endpoint)
      assert {:ok, ^sock1, "s1-2"} = FakeTransport.peer_take_sent_any(endpoint)
      assert :empty = FakeTransport.peer_take_sent_any(endpoint)
      assert :sys.get_state(endpoint).outbox == []

      # Same cross-socket FIFO guarantee in peer_recv_any, preventing starvation by a busy sock1
      assert :ok = FakeTransport.send(sock2, "older-s2", :infinity)
      assert :ok = FakeTransport.send(sock1, "busy-s1-1", :infinity)
      assert :ok = FakeTransport.send(sock1, "busy-s1-2", :infinity)
      assert :ok = FakeTransport.send(sock2, "newer-s2", :infinity)
      assert :ok = FakeTransport.send(sock1, "busy-s1-3", :infinity)

      assert {:ok, ^sock2, "older-s2"} = FakeTransport.peer_recv_any(endpoint, 100)
      assert {:ok, ^sock1, "busy-s1-1"} = FakeTransport.peer_recv_any(endpoint, 100)
      assert {:ok, ^sock1, "busy-s1-2"} = FakeTransport.peer_recv_any(endpoint, 100)
      assert {:ok, ^sock2, "newer-s2"} = FakeTransport.peer_recv_any(endpoint, 100)
      assert {:ok, ^sock1, "busy-s1-3"} = FakeTransport.peer_recv_any(endpoint, 100)
      assert :sys.get_state(endpoint).outbox == []
    end

    test "targeted per-socket dequeue preserves remaining cross-socket FIFO order" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock1} = FakeTransport.connect(endpoint, :infinity)
      {:ok, sock2} = FakeTransport.connect(endpoint, :infinity)

      assert :ok = FakeTransport.send(sock2, "a", :infinity)
      assert :ok = FakeTransport.send(sock1, "b", :infinity)
      assert :ok = FakeTransport.send(sock2, "c", :infinity)
      assert :ok = FakeTransport.send(sock1, "d", :infinity)

      # Targeted take on sock2 removes only sock2's oldest frame
      assert {:ok, "a"} = FakeTransport.peer_take_sent(sock2)
      assert {:ok, ^sock1, "b"} = FakeTransport.peer_take_sent_any(endpoint)
      assert {:ok, ^sock2, "c"} = FakeTransport.peer_take_sent_any(endpoint)
      assert {:ok, ^sock1, "d"} = FakeTransport.peer_take_sent_any(endpoint)
      assert :empty = FakeTransport.peer_take_sent_any(endpoint)

      # Targeted recv on sock1 removes an interior entry without reordering sock2
      assert :ok = FakeTransport.send(sock2, "e", :infinity)
      assert :ok = FakeTransport.send(sock1, "f", :infinity)
      assert :ok = FakeTransport.send(sock2, "g", :infinity)
      assert :ok = FakeTransport.send(sock1, "h", :infinity)

      assert {:ok, "f"} = FakeTransport.peer_recv(sock1, 100)
      assert {:ok, ^sock2, "e"} = FakeTransport.peer_recv_any(endpoint, 100)
      assert {:ok, ^sock2, "g"} = FakeTransport.peer_recv_any(endpoint, 100)
      assert {:ok, "h"} = FakeTransport.peer_take_sent(endpoint)
      assert :empty = FakeTransport.peer_take_sent_any(endpoint)
      assert :sys.get_state(endpoint).outbox == []
    end

    test "FIFO ordering skips peer-closed/errored sockets and prunes outbox entries on connection drop" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock1} = FakeTransport.connect(endpoint, :infinity)
      {:ok, sock2} = FakeTransport.connect(endpoint, :infinity)
      {:ok, sock3} = FakeTransport.connect(endpoint, :infinity)
      {:ok, sock4} = FakeTransport.connect(endpoint, :infinity)

      assert :ok = FakeTransport.send(sock1, "s1-closed-1", :infinity)
      assert :ok = FakeTransport.send(sock4, "s4-1", :infinity)
      assert :ok = FakeTransport.send(sock2, "s2-errored-1", :infinity)
      assert :ok = FakeTransport.send(sock3, "s3-1", :infinity)
      assert :ok = FakeTransport.send(sock1, "s1-closed-2", :infinity)
      assert :ok = FakeTransport.send(sock4, "s4-2", :infinity)
      assert :ok = FakeTransport.send(sock3, "s3-2", :infinity)

      assert :ok = FakeTransport.peer_close(sock1)
      assert :ok = FakeTransport.peer_error(sock2, :econnreset)

      # Open sockets dequeue in cross-socket FIFO order (sock4 before sock3), skipping sock1/sock2
      assert {:ok, ^sock4, "s4-1"} = FakeTransport.peer_take_sent_any(endpoint)
      assert {:ok, ^sock3, "s3-1"} = FakeTransport.peer_recv_any(endpoint, 100)

      # Closing sock4 drops its remaining queued frame from the endpoint FIFO immediately
      assert :ok = FakeTransport.close(sock4)
      assert {:ok, ^sock3, "s3-2"} = FakeTransport.peer_take_sent_any(endpoint)
      assert :empty = FakeTransport.peer_take_sent_any(endpoint)

      # Direct inspection of passive peer-closed/errored sockets still works in per-socket FIFO
      assert {:ok, "s1-closed-1"} = FakeTransport.peer_take_sent(sock1)
      assert {:ok, "s1-closed-2"} = FakeTransport.peer_recv(sock1, 100)
      assert {:error, :closed} = FakeTransport.peer_recv(sock1, 100)

      # Consuming passive terminal status drops any unconsumed outbox entries for that socket
      assert {:error, :closed} = FakeTransport.recv(sock1, 0, 50)
      assert {:error, :econnreset} = FakeTransport.recv(sock2, 0, 50)
      assert :ok = FakeTransport.close(sock3)
      assert :sys.get_state(endpoint).connections == []
      assert :sys.get_state(endpoint).outbox == []

      # Owner crash prunes buffered frames for the crashed owner's socket only
      parent = self()

      {owner, owner_ref} =
        spawn_monitor(fn ->
          {:ok, doomed} = FakeTransport.connect(endpoint, :infinity)
          :ok = FakeTransport.send(doomed, "from-doomed", :infinity)
          send(parent, {:doomed_ready, doomed})

          receive do
            :die -> :ok
          end
        end)

      assert_receive {:doomed_ready, _doomed}
      {:ok, survivor} = FakeTransport.connect(endpoint, :infinity)
      assert :ok = FakeTransport.send(survivor, "from-survivor", :infinity)

      send(owner, :die)
      assert_receive {:DOWN, ^owner_ref, :process, ^owner, :normal}
      wait_until(fn -> length(:sys.get_state(endpoint).connections) == 1 end)

      assert {:ok, ^survivor, "from-survivor"} = FakeTransport.peer_take_sent_any(endpoint)
      assert :empty = FakeTransport.peer_take_sent_any(endpoint)
      assert :sys.get_state(endpoint).outbox == []

      # Endpoint-wide peer_close prunes active connections' outboxes while keeping passive ones until observed
      {:ok, active_sock} = FakeTransport.connect(endpoint, :infinity)
      assert :ok = FakeTransport.setopts(active_sock, active: true)
      assert :ok = FakeTransport.send(active_sock, "active-buffered", :infinity)
      assert :ok = FakeTransport.send(survivor, "passive-buffered", :infinity)

      assert :ok = FakeTransport.peer_close(endpoint)
      assert_receive active_closed_msg
      assert :closed = FakeTransport.handle_msg(active_closed_msg, active_sock)

      assert [{survivor_id, "passive-buffered"}] = :sys.get_state(endpoint).outbox
      assert survivor_id == survivor.id
      assert {:error, :closed} = FakeTransport.recv(survivor, 0, 50)
      assert :sys.get_state(endpoint).connections == []
      assert :sys.get_state(endpoint).outbox == []
    end

    test "exiting waiters clear pending recv and peer_recv slots without losing data" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock} = FakeTransport.connect(endpoint, :infinity)

      {reader, reader_ref} = spawn_monitor(fn -> FakeTransport.recv(sock, 4, :infinity) end)

      wait_until(fn ->
        match?([%{pending_recv: r}] when r != nil, :sys.get_state(endpoint).connections)
      end)

      Process.exit(reader, :kill)
      assert_receive {:DOWN, ^reader_ref, :process, ^reader, :killed}
      wait_until(fn -> match?([%{pending_recv: nil}], :sys.get_state(endpoint).connections) end)

      assert :ok = FakeTransport.peer_send(sock, "data")
      assert {:ok, "data"} = FakeTransport.recv(sock, 4, 100)

      {peer_waiter, peer_ref} = spawn_monitor(fn -> FakeTransport.peer_recv(sock, :infinity) end)
      wait_until(fn -> :sys.get_state(endpoint).pending_peer_recv != nil end)
      Process.exit(peer_waiter, :kill)
      assert_receive {:DOWN, ^peer_ref, :process, ^peer_waiter, :killed}
      wait_until(fn -> :sys.get_state(endpoint).pending_peer_recv == nil end)

      assert :ok = FakeTransport.send(sock, "outbound", :infinity)
      assert {:ok, "outbound"} = FakeTransport.peer_recv(sock, 100)
    end

    test "rejects fixed-length recv blocked by a tuple frame and delivers nil peer errors consistently" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock} = FakeTransport.connect(endpoint, :infinity)

      assert :ok = FakeTransport.peer_send(sock, "ab")
      assert :ok = FakeTransport.peer_send(sock, {:tuple_frame, :msg})
      assert {:error, :invalid_frame} = FakeTransport.recv(sock, 4, 100)
      assert {:ok, "ab"} = FakeTransport.recv(sock, 0, 100)
      assert {:ok, {:tuple_frame, :msg}} = FakeTransport.recv(sock, 0, 100)

      assert :ok = FakeTransport.setopts(sock, active: :once)
      assert :ok = FakeTransport.peer_error(sock, nil)
      assert_receive nil_err_msg
      assert {:error, nil} = FakeTransport.handle_msg(nil_err_msg, sock)
    end
  end

  describe "FakeDevicePeer" do
    test "drives reply, delay, fail_tls, drop, and unsolicited frames" do
      # :reply with TupleCodec map responder
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock} = FakeTransport.connect(endpoint, :infinity)
      assert :ok = FakeTransport.setopts(sock, active: :once)

      {:ok, req} = TupleCodec.encode(:ping)
      {:ok, resp} = TupleCodec.encode(:pong)
      assert :ok = FakeTransport.send(sock, req, :infinity)

      peer_state =
        FakeDevicePeer.init(%{transport: endpoint},
          responder: {:map, %{req => {:reply, resp}}},
          allow_reply?: true,
          allow_delay?: false,
          allow_tls_fail?: false,
          allow_drop?: false
        )

      assert {:ok, %{replied?: true}} = FakeDevicePeer.turn(peer_state)
      assert_receive msg
      assert {:data, ^resp} = FakeTransport.handle_msg(msg, sock)
      assert {:ok, [:pong], _} = TupleCodec.decode(TupleCodec.new(0), resp)

      # Secondary peer instance stops immediately
      peer2_state = FakeDevicePeer.init(%{transport: endpoint}, [])
      assert peer2_state.active? == false
      assert {:stop, :normal, _} = FakeDevicePeer.turn(peer2_state)

      # :delay is a no-op
      delay_state = %{peer_state | allow_reply?: false, allow_delay?: true}
      assert {:ok, ^delay_state} = FakeDevicePeer.turn(delay_state)

      # :fail_tls marks TLS upgrade to fail
      fail_tls_state = %{
        peer_state
        | allow_reply?: false,
          allow_delay?: false,
          allow_tls_fail?: true,
          tls_error: :bad_cert
      }

      assert {:ok, %{tls_failed?: true}} = FakeDevicePeer.turn(fail_tls_state)
      assert {:error, :bad_cert} = FakeTransport.upgrade_tls(sock, :creds, :infinity)

      # :drop closes connection and stops peer with :closed
      {:ok, endpoint2} = FakeTransport.start_link()
      {:ok, sock2} = FakeTransport.connect(endpoint2, :infinity)
      assert :ok = FakeTransport.setopts(sock2, active: :once)

      drop_state =
        FakeDevicePeer.init(%{transport: endpoint2},
          allow_reply?: false,
          allow_delay?: false,
          allow_tls_fail?: false,
          allow_drop?: true
        )

      assert {:stop, :closed, %{closed?: true}} = FakeDevicePeer.turn(drop_state)
      assert_receive drop_msg
      assert :closed = FakeTransport.handle_msg(drop_msg, sock2)
    end

    test "pushes unsolicited frames when outbox is empty" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock} = FakeTransport.connect(endpoint, :infinity)
      assert :ok = FakeTransport.setopts(sock, active: true)
      {:ok, event} = TupleCodec.encode({:attached, 1})

      state =
        FakeDevicePeer.init(%{transport: endpoint},
          unsolicited: [event],
          allow_reply?: true,
          allow_delay?: false,
          allow_tls_fail?: false,
          allow_drop?: false
        )

      assert {:ok, %{unsolicited: [], replied?: true}} = FakeDevicePeer.turn(state)
      assert_receive msg
      assert {:data, ^event} = FakeTransport.handle_msg(msg, sock)
    end

    test "pushes unsolicited frames to an open sibling when earlier sockets are peer-closed or peer-errored" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, stale_req} = TupleCodec.encode(:stale)
      {:ok, ev1} = TupleCodec.encode({:event, 1})
      {:ok, ev2} = TupleCodec.encode({:event, 2})

      # Before any connection exists, unsolicited frame waits without stopping the peer
      state =
        FakeDevicePeer.init(%{transport: endpoint},
          unsolicited: [ev1, ev2],
          wait_for_send?: false,
          allow_reply?: true,
          allow_delay?: false,
          allow_tls_fail?: false,
          allow_drop?: false
        )

      assert {:ok, %{unsolicited: [^ev1, ^ev2], replied?: false, closed?: false} = state} =
               FakeDevicePeer.turn(state)

      {:ok, closed_sock} = FakeTransport.connect(endpoint, :infinity)
      {:ok, errored_sock} = FakeTransport.connect(endpoint, :infinity)
      {:ok, nil_errored_sock} = FakeTransport.connect(endpoint, :infinity)
      {:ok, open_sock} = FakeTransport.connect(endpoint, :infinity)
      assert :ok = FakeTransport.setopts(open_sock, active: true)

      assert :ok = FakeTransport.send(closed_sock, stale_req, :infinity)
      assert :ok = FakeTransport.peer_close(closed_sock)
      assert :ok = FakeTransport.send(errored_sock, stale_req, :infinity)
      assert :ok = FakeTransport.peer_error(errored_sock, :econnreset)
      assert :ok = FakeTransport.peer_error(nil_errored_sock, nil)

      # Polling skips stale outboxes (:empty) and pushes unsolicited frames to open_sock
      assert {:ok, %{unsolicited: [^ev2], replied?: true, closed?: false} = state2} =
               FakeDevicePeer.turn(state)

      assert_receive msg1
      assert {:data, ^ev1} = FakeTransport.handle_msg(msg1, open_sock)
      refute_receive _

      assert {:ok, %{unsolicited: [], replied?: true, closed?: false} = state3} =
               FakeDevicePeer.turn(state2)

      assert_receive msg2
      assert {:data, ^ev2} = FakeTransport.handle_msg(msg2, open_sock)
      refute_receive _

      # Once unsolicited is empty, polling stays alive
      assert {:ok, %{unsolicited: [], closed?: false}} = FakeDevicePeer.turn(state3)

      # Passive terminal statuses on earlier sockets remain untouched
      assert {:error, :closed} = FakeTransport.recv(closed_sock, 0, 50)
      assert {:error, :econnreset} = FakeTransport.recv(errored_sock, 0, 50)
      assert {:error, nil} = FakeTransport.recv(nil_errored_sock, 0, 50)
    end

    test "stops cleanly on unsolicited push when all remaining sockets are peer-closed or peer-errored" do
      {:ok, ev} = TupleCodec.encode({:event, :undeliverable})

      for terminal <- [:closed, {:error, :econnreset}, {:error, nil}] do
        {:ok, endpoint} = FakeTransport.start_link()
        {:ok, sock1} = FakeTransport.connect(endpoint, :infinity)
        {:ok, sock2} = FakeTransport.connect(endpoint, :infinity)

        assert :ok = FakeTransport.peer_close(sock1)

        case terminal do
          :closed -> assert :ok = FakeTransport.peer_close(sock2)
          {:error, reason} -> assert :ok = FakeTransport.peer_error(sock2, reason)
        end

        state =
          FakeDevicePeer.init(%{transport: endpoint},
            unsolicited: [ev],
            wait_for_send?: false,
            allow_reply?: true,
            allow_delay?: false,
            allow_tls_fail?: false,
            allow_drop?: false
          )

        assert {:stop, :normal, %{unsolicited: [^ev], closed?: true}} =
                 FakeDevicePeer.turn(state)
      end
    end

    test "does not route replies to another socket when the requesting socket closes mid-turn" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock1} = FakeTransport.connect(endpoint, :infinity)
      {:ok, sock2} = FakeTransport.connect(endpoint, :infinity)
      assert :ok = FakeTransport.setopts(sock2, active: true)

      {:ok, req} = TupleCodec.encode(:ping)
      {:ok, resp} = TupleCodec.encode(:pong)
      assert :ok = FakeTransport.send(sock1, req, :infinity)

      responder = fn ^req ->
        assert :ok = FakeTransport.close(sock1)
        {:reply, resp}
      end

      state =
        FakeDevicePeer.init(%{transport: endpoint},
          responder: responder,
          allow_reply?: true,
          allow_delay?: false,
          allow_tls_fail?: false,
          allow_drop?: false
        )

      assert {:stop, :normal, %{closed?: true}} = FakeDevicePeer.turn(state)
      refute_receive _
    end

    test "handles subsequent turns cleanly after one-shot fail_tls exhausts enabled choices" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, _sock} = FakeTransport.connect(endpoint, :infinity)

      state =
        FakeDevicePeer.init(%{transport: endpoint},
          allow_reply?: false,
          allow_delay?: false,
          allow_tls_fail?: true,
          allow_drop?: false
        )

      assert {:ok, %{tls_failed?: true} = state2} = FakeDevicePeer.turn(state)
      assert {:ok, ^state2} = FakeDevicePeer.turn(state2)
    end

    test "services the second socket on a shared endpoint in both polling and blocking modes" do
      {:ok, req} = TupleCodec.encode(:ping_second)
      {:ok, resp} = TupleCodec.encode(:pong_second)
      replies = %{req => {:reply, resp}}

      # Polling path (wait_for_send?: false)
      {:ok, endpoint1} = FakeTransport.start_link()
      {:ok, sock1a} = FakeTransport.connect(endpoint1, :infinity)
      {:ok, sock1b} = FakeTransport.connect(endpoint1, :infinity)
      assert :ok = FakeTransport.setopts(sock1a, active: true)
      assert :ok = FakeTransport.setopts(sock1b, active: true)
      assert :ok = FakeTransport.send(sock1b, req, :infinity)

      poll_state =
        FakeDevicePeer.init(%{transport: endpoint1},
          responder: {:map, replies},
          wait_for_send?: false,
          allow_reply?: true,
          allow_delay?: false,
          allow_tls_fail?: false,
          allow_drop?: false
        )

      assert {:ok, %{replied?: true}} = FakeDevicePeer.turn(poll_state)
      assert_receive msg1
      assert {:data, ^resp} = FakeTransport.handle_msg(msg1, sock1b)
      assert :ignore = FakeTransport.handle_msg(msg1, sock1a)
      refute_receive _

      # Blocking path (wait_for_send?: true)
      {:ok, endpoint2} = FakeTransport.start_link()
      {:ok, sock2a} = FakeTransport.connect(endpoint2, :infinity)
      {:ok, sock2b} = FakeTransport.connect(endpoint2, :infinity)
      assert :ok = FakeTransport.setopts(sock2a, active: true)
      assert :ok = FakeTransport.setopts(sock2b, active: true)

      block_state =
        FakeDevicePeer.init(%{transport: endpoint2},
          responder: {:map, replies},
          wait_for_send?: true,
          allow_reply?: true,
          allow_delay?: false,
          allow_tls_fail?: false,
          allow_drop?: false
        )

      turn_task = Task.async(fn -> FakeDevicePeer.turn(block_state) end)
      wait_until(fn -> :sys.get_state(endpoint2).pending_peer_recv != nil end)

      assert :ok = FakeTransport.send(sock2b, req, :infinity)
      assert {:ok, %{replied?: true}} = Task.await(turn_task)
      assert_receive msg2
      assert {:data, ^resp} = FakeTransport.handle_msg(msg2, sock2b)
      assert :ignore = FakeTransport.handle_msg(msg2, sock2a)
      refute_receive _
    end

    test "routes distinct replies to both sockets sharing an endpoint" do
      {:ok, endpoint} = FakeTransport.start_link()
      {:ok, sock1} = FakeTransport.connect(endpoint, :infinity)
      {:ok, sock2} = FakeTransport.connect(endpoint, :infinity)
      assert :ok = FakeTransport.setopts(sock1, active: true)
      assert :ok = FakeTransport.setopts(sock2, active: true)

      {:ok, req1} = TupleCodec.encode(:req1)
      {:ok, resp1} = TupleCodec.encode(:resp1)
      {:ok, req2} = TupleCodec.encode(:req2)
      {:ok, resp2} = TupleCodec.encode(:resp2)

      assert :ok = FakeTransport.send(sock1, req1, :infinity)
      assert :ok = FakeTransport.send(sock2, req2, :infinity)

      state =
        FakeDevicePeer.init(%{transport: endpoint},
          responder: {:map, %{req1 => {:reply, resp1}, req2 => {:reply, resp2}}},
          allow_reply?: true,
          allow_delay?: false,
          allow_tls_fail?: false,
          allow_drop?: false
        )

      assert {:ok, state2} = FakeDevicePeer.turn(state)
      assert {:ok, %{replied?: true}} = FakeDevicePeer.turn(state2)

      assert_receive m1
      assert_receive m2

      decoded =
        Enum.map([m1, m2], fn msg ->
          cond do
            FakeTransport.handle_msg(msg, sock1) != :ignore ->
              {:sock1, FakeTransport.handle_msg(msg, sock1)}

            FakeTransport.handle_msg(msg, sock2) != :ignore ->
              {:sock2, FakeTransport.handle_msg(msg, sock2)}
          end
        end)

      assert {:sock1, {:data, resp1}} in decoded
      assert {:sock2, {:data, resp2}} in decoded
      refute_receive _
    end

    test "skips already peer-closed and peer-errored passive sockets while servicing open siblings" do
      {:ok, stale_req1} = TupleCodec.encode(:stale_closed)
      {:ok, stale_req2} = TupleCodec.encode(:stale_errored)
      {:ok, open_req} = TupleCodec.encode(:open_req)
      {:ok, open_resp} = TupleCodec.encode(:open_resp)

      replies = %{
        stale_req1 => {:reply, open_resp},
        stale_req2 => {:reply, open_resp},
        open_req => {:reply, open_resp}
      }

      # Polling mode (wait_for_send?: false)
      {:ok, endpoint1} = FakeTransport.start_link()
      {:ok, closed1} = FakeTransport.connect(endpoint1, :infinity)
      {:ok, errored1} = FakeTransport.connect(endpoint1, :infinity)
      {:ok, open1} = FakeTransport.connect(endpoint1, :infinity)
      assert :ok = FakeTransport.setopts(open1, active: true)

      assert :ok = FakeTransport.send(closed1, stale_req1, :infinity)
      assert :ok = FakeTransport.peer_close(closed1)
      assert :ok = FakeTransport.send(errored1, stale_req2, :infinity)
      assert :ok = FakeTransport.peer_error(errored1, :econnreset)
      assert :ok = FakeTransport.send(open1, open_req, :infinity)

      poll_state =
        FakeDevicePeer.init(%{transport: endpoint1},
          responder: {:map, replies},
          wait_for_send?: false,
          allow_reply?: true,
          allow_delay?: false,
          allow_tls_fail?: false,
          allow_drop?: false
        )

      assert {:ok, %{replied?: true, closed?: false} = poll_state2} =
               FakeDevicePeer.turn(poll_state)

      assert_receive msg1
      assert {:data, ^open_resp} = FakeTransport.handle_msg(msg1, open1)
      refute_receive _

      # A subsequent poll turn stays alive instead of selecting stale outboxes and exiting
      assert {:ok, %{closed?: false}} = FakeDevicePeer.turn(poll_state2)

      # Blocking mode (wait_for_send?: true) with buffered open request
      {:ok, endpoint2} = FakeTransport.start_link()
      {:ok, closed2} = FakeTransport.connect(endpoint2, :infinity)
      {:ok, errored2} = FakeTransport.connect(endpoint2, :infinity)
      {:ok, open2} = FakeTransport.connect(endpoint2, :infinity)
      assert :ok = FakeTransport.setopts(open2, active: true)

      assert :ok = FakeTransport.send(closed2, stale_req1, :infinity)
      assert :ok = FakeTransport.peer_close(closed2)
      assert :ok = FakeTransport.send(errored2, stale_req2, :infinity)
      assert :ok = FakeTransport.peer_error(errored2, :econnreset)
      assert :ok = FakeTransport.send(open2, open_req, :infinity)

      block_state =
        FakeDevicePeer.init(%{transport: endpoint2},
          responder: {:map, replies},
          wait_for_send?: true,
          allow_reply?: true,
          allow_delay?: false,
          allow_tls_fail?: false,
          allow_drop?: false
        )

      assert {:ok, %{replied?: true, closed?: false} = block_state2} =
               FakeDevicePeer.turn(block_state)

      assert_receive msg2
      assert {:data, ^open_resp} = FakeTransport.handle_msg(msg2, open2)
      refute_receive _

      # Blocking mode parks on open sibling instead of picking stale outboxes
      turn_task = Task.async(fn -> FakeDevicePeer.turn(block_state2) end)
      wait_until(fn -> :sys.get_state(endpoint2).pending_peer_recv != nil end)

      assert :ok = FakeTransport.send(open2, open_req, :infinity)
      assert {:ok, %{replied?: true, closed?: false}} = Task.await(turn_task)
      assert_receive msg3
      assert {:data, ^open_resp} = FakeTransport.handle_msg(msg3, open2)
      refute_receive _
    end

    test "services multi-socket requests in cross-socket FIFO order without starvation" do
      {:ok, req1a} = TupleCodec.encode(:req1a)
      {:ok, resp1a} = TupleCodec.encode(:resp1a)
      {:ok, req1b} = TupleCodec.encode(:req1b)
      {:ok, resp1b} = TupleCodec.encode(:resp1b)
      {:ok, req2a} = TupleCodec.encode(:req2a)
      {:ok, resp2a} = TupleCodec.encode(:resp2a)
      {:ok, req2b} = TupleCodec.encode(:req2b)
      {:ok, resp2b} = TupleCodec.encode(:resp2b)

      replies = %{
        req1a => {:reply, resp1a},
        req1b => {:reply, resp1b},
        req2a => {:reply, resp2a},
        req2b => {:reply, resp2b}
      }

      # Polling mode (wait_for_send?: false)
      {:ok, endpoint1} = FakeTransport.start_link()
      {:ok, sock1a} = FakeTransport.connect(endpoint1, :infinity)
      {:ok, sock1b} = FakeTransport.connect(endpoint1, :infinity)
      assert :ok = FakeTransport.setopts(sock1a, active: true)
      assert :ok = FakeTransport.setopts(sock1b, active: true)

      assert :ok = FakeTransport.send(sock1b, req2a, :infinity)
      assert :ok = FakeTransport.send(sock1a, req1a, :infinity)
      assert :ok = FakeTransport.send(sock1b, req2b, :infinity)
      assert :ok = FakeTransport.send(sock1a, req1b, :infinity)

      poll_state =
        FakeDevicePeer.init(%{transport: endpoint1},
          responder: {:map, replies},
          wait_for_send?: false,
          allow_reply?: true,
          allow_delay?: false,
          allow_tls_fail?: false,
          allow_drop?: false
        )

      {:ok, poll_state} = FakeDevicePeer.turn(poll_state)
      assert_receive m1
      assert {:data, ^resp2a} = FakeTransport.handle_msg(m1, sock1b)

      {:ok, poll_state} = FakeDevicePeer.turn(poll_state)
      assert_receive m2
      assert {:data, ^resp1a} = FakeTransport.handle_msg(m2, sock1a)

      {:ok, poll_state} = FakeDevicePeer.turn(poll_state)
      assert_receive m3
      assert {:data, ^resp2b} = FakeTransport.handle_msg(m3, sock1b)

      {:ok, _poll_state} = FakeDevicePeer.turn(poll_state)
      assert_receive m4
      assert {:data, ^resp1b} = FakeTransport.handle_msg(m4, sock1a)
      refute_receive _

      # Blocking mode (wait_for_send?: true)
      {:ok, endpoint2} = FakeTransport.start_link()
      {:ok, sock2a} = FakeTransport.connect(endpoint2, :infinity)
      {:ok, sock2b} = FakeTransport.connect(endpoint2, :infinity)
      assert :ok = FakeTransport.setopts(sock2a, active: true)
      assert :ok = FakeTransport.setopts(sock2b, active: true)

      assert :ok = FakeTransport.send(sock2b, req2a, :infinity)
      assert :ok = FakeTransport.send(sock2a, req1a, :infinity)

      block_state =
        FakeDevicePeer.init(%{transport: endpoint2},
          responder: {:map, replies},
          wait_for_send?: true,
          allow_reply?: true,
          allow_delay?: false,
          allow_tls_fail?: false,
          allow_drop?: false
        )

      {:ok, block_state} = FakeDevicePeer.turn(block_state)
      assert_receive bm1
      assert {:data, ^resp2a} = FakeTransport.handle_msg(bm1, sock2b)

      {:ok, _block_state} = FakeDevicePeer.turn(block_state)
      assert_receive bm2
      assert {:data, ^resp1a} = FakeTransport.handle_msg(bm2, sock2a)
      refute_receive _
    end
  end

  defp wait_until(pred), do: Sync.wait_until(pred)
end
