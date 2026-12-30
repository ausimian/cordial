defmodule Cordial.Server.LockdownConnTest do
  use ExUnit.Case, async: true

  alias Cordial.Codec.Length
  alias Cordial.Error
  alias Cordial.Server.LockdownConn
  alias Cordial.Test.{FakeTransport, Sync, TupleCodec}
  alias Cordial.Wire.LengthFrame

  defmodule TimedFakeTransport do
    @behaviour Cordial.Transport

    @impl true
    def connect({endpoint, observer, mode}, timeout) do
      case FakeTransport.connect(endpoint, timeout) do
        {:ok, sock} -> {:ok, {sock, observer, mode}}
        {:error, _} = err -> err
      end
    end

    @impl true
    def send({sock, observer, mode}, payload, timeout) do
      Kernel.send(observer, {:send_called, timeout})

      case {mode, payload} do
        {:stall, {:tuple_frame, %{"Request" => "QueryType"}}} ->
          Process.sleep(timeout)
          {:error, :timeout}

        {:late, _} ->
          :ok = FakeTransport.send(sock, payload, timeout)
          receive do: (:resume_write -> :ok)

        _ ->
          FakeTransport.send(sock, payload, timeout)
      end
    end

    @impl true
    def recv({sock, _observer, _mode}, len, timeout), do: FakeTransport.recv(sock, len, timeout)

    @impl true
    def setopts({sock, _observer, _mode}, opts), do: FakeTransport.setopts(sock, opts)

    @impl true
    def controlling_process({sock, _observer, _mode}, pid),
      do: FakeTransport.controlling_process(sock, pid)

    @impl true
    def upgrade_tls({sock, observer, mode}, creds, timeout) do
      Kernel.send(observer, {:upgrade_tls_called, timeout})

      case mode do
        :timeout ->
          {:error, :timeout}

        :ok ->
          case FakeTransport.upgrade_tls(sock, creds, timeout) do
            {:ok, tls_sock} -> {:ok, {tls_sock, observer, mode}}
            {:error, _} = err -> err
          end
      end
    end

    @impl true
    def close({sock, _observer, _mode}), do: FakeTransport.close(sock)

    @impl true
    def handle_msg(msg, {sock, _observer, _mode}), do: FakeTransport.handle_msg(msg, sock)
  end

  defmodule ExpireOnUpgrade do
    alias Cordial.Server.RequestTimer

    defdelegate arm(from, timeout), to: RequestTimer
    def remaining(_timers, {_, :upgrading_tls}), do: 0
    def remaining(timers, pending), do: RequestTimer.remaining(timers, pending)
  end

  defmodule GatedCodec do
    @behaviour Cordial.Codec

    @impl true
    defdelegate new(limit), to: TupleCodec
    @impl true
    defdelegate decode(state, data), to: TupleCodec
    @impl true
    defdelegate buffered?(state), to: TupleCodec

    @impl true
    def encode(%{"Request" => "StartSession", "HostID" => observer} = msg) do
      send(observer, :encoding)
      receive do: (:finish_encoding -> TupleCodec.encode(msg))
    end

    def encode(msg), do: TupleCodec.encode(msg)
  end

  # Ignores its upgrade_tls/3 timeout, so the handshake can outlive the deadline.
  defmodule SlowUpgradeTransport do
    @behaviour Cordial.Transport

    @impl true
    def connect({endpoint, observer}, timeout) do
      case FakeTransport.connect(endpoint, timeout) do
        {:ok, sock} -> {:ok, {sock, observer}}
        {:error, _} = err -> err
      end
    end

    @impl true
    def send({sock, _observer}, payload, timeout), do: FakeTransport.send(sock, payload, timeout)

    @impl true
    def recv({sock, _observer}, len, timeout), do: FakeTransport.recv(sock, len, timeout)

    @impl true
    def setopts({sock, _observer}, opts), do: FakeTransport.setopts(sock, opts)

    @impl true
    def controlling_process({sock, _observer}, pid),
      do: FakeTransport.controlling_process(sock, pid)

    @impl true
    def upgrade_tls({sock, observer}, creds, timeout) do
      Kernel.send(observer, {:upgrade_started, self()})

      receive do
        :finish_upgrade ->
          case FakeTransport.upgrade_tls(sock, creds, timeout) do
            {:ok, tls_sock} -> {:ok, {tls_sock, observer}}
            {:error, _} = err -> err
          end
      end
    end

    @impl true
    def close({sock, _observer}), do: FakeTransport.close(sock)

    @impl true
    def handle_msg(msg, {sock, _observer}), do: FakeTransport.handle_msg(msg, sock)
  end

  # Mirrors Cordial.Lockdown: connect in the caller, start an unattached
  # conn, hand the socket over, then attach.
  defp start_attached(opts) do
    {endpoint, opts} = Keyword.pop!(opts, :endpoint)
    transport = Keyword.fetch!(opts, :transport)
    {:ok, sock} = transport.connect(endpoint, :infinity)
    {:ok, conn} = LockdownConn.start_link(opts)
    :ok = transport.controlling_process(sock, conn)
    :ok = LockdownConn.attach(conn, sock)
    {:ok, conn}
  end

  defp wait_for_queue(pid, len) do
    case Process.info(pid, :message_queue_len) do
      {:message_queue_len, n} when n >= len ->
        :ok

      _ ->
        Process.sleep(1)
        wait_for_queue(pid, len)
    end
  end

  defp resume_after_queued_expiry(conn, task) do
    assert {:error, %Error{reason: :timeout}} = Task.await(task)
    assert length(:sys.get_state(conn).machine.queue) == 2
    {:messages, messages} = Process.info(conn, :messages)
    refute match?([{:request_timeout, _} | _], messages)
    :ok = :sys.resume(conn)
  end

  defp length_frame!(map) do
    {:ok, bin} = Length.encode(map)
    bin
  end

  describe "full lockdownd lifecycle via Codec.Length and Wire.Buffer" do
    test "handles query_type, get_value, pair/validate/unpair, TLS start_session, start_service, and stop_session" do
      {:ok, endpoint} = FakeTransport.start_link(notify: self())

      {:ok, conn} =
        start_attached(
          transport: FakeTransport,
          codec: Length,
          endpoint: endpoint
        )

      assert_receive {:fake_transport_connected, sock_id}

      # 1. query_type with fragmented binary response
      qt_task = Task.async(fn -> LockdownConn.query_type(conn) end)
      assert {:ok, qt_req_bin} = FakeTransport.peer_recv(endpoint, 5_000)
      assert {:ok, %{"Request" => "QueryType"}} = LengthFrame.decode_plist(qt_req_bin)

      qt_resp = length_frame!(%{"Type" => "com.apple.mobile.lockdown"})
      <<part1::binary-size(5), part2::binary-size(11), part3::binary>> = qt_resp
      assert :ok = FakeTransport.peer_send(endpoint, part1)
      assert :ok = FakeTransport.peer_send(endpoint, part2)
      assert :ok = FakeTransport.peer_send(endpoint, part3)
      assert {:ok, "com.apple.mobile.lockdown"} = Task.await(qt_task)

      # 2. get_value with domain and key
      gv_task =
        Task.async(fn ->
          LockdownConn.get_value(conn, domain: "com.apple.disk_usage", key: "TotalDataCapacity")
        end)

      assert {:ok, gv_req_bin} = FakeTransport.peer_recv(endpoint, 5_000)

      assert {:ok,
              %{
                "Request" => "GetValue",
                "Domain" => "com.apple.disk_usage",
                "Key" => "TotalDataCapacity"
              }} = LengthFrame.decode_plist(gv_req_bin)

      assert :ok = FakeTransport.peer_send(endpoint, length_frame!(%{"Value" => 128_000}))
      assert {:ok, 128_000} = Task.await(gv_task)

      # 3. start_service before authentication fails immediately without sending a wire frame
      assert {:error, %Error{reason: :not_authenticated}} =
               LockdownConn.start_service(conn, "com.apple.syslog_relay")

      assert :empty = FakeTransport.peer_take_sent(endpoint)

      # 4. pair, validate_pair, unpair keep pair_record intact
      pair_record = %{"HostCertificate" => "cert-data", "HostID" => "host-1"}

      pair_task = Task.async(fn -> LockdownConn.pair(conn, pair_record) end)
      assert {:ok, pair_req_bin} = FakeTransport.peer_recv(endpoint, 5_000)

      assert {:ok, %{"Request" => "Pair", "PairRecord" => ^pair_record}} =
               LengthFrame.decode_plist(pair_req_bin)

      assert :ok = FakeTransport.peer_send(endpoint, length_frame!(%{"EscrowBag" => "bag"}))
      assert {:ok, %{"EscrowBag" => "bag"}} = Task.await(pair_task)

      vp_task = Task.async(fn -> LockdownConn.validate_pair(conn, pair_record) end)
      assert {:ok, vp_req_bin} = FakeTransport.peer_recv(endpoint, 5_000)

      assert {:ok, %{"Request" => "ValidatePair", "PairRecord" => ^pair_record}} =
               LengthFrame.decode_plist(vp_req_bin)

      assert :ok = FakeTransport.peer_send(endpoint, length_frame!(%{}))
      assert :ok = Task.await(vp_task)

      unpair_task = Task.async(fn -> LockdownConn.unpair(conn, pair_record) end)
      assert {:ok, unpair_req_bin} = FakeTransport.peer_recv(endpoint, 5_000)

      assert {:ok, %{"Request" => "Unpair", "PairRecord" => ^pair_record}} =
               LengthFrame.decode_plist(unpair_req_bin)

      assert :ok = FakeTransport.peer_send(endpoint, length_frame!(%{}))
      assert :ok = Task.await(unpair_task)

      # 5. start_session with EnableSessionSSL: true upgrades TLS with opaque pair_record
      opaque_creds = {:opaque_pair_record, make_ref(), :secret}

      ss_task =
        Task.async(fn -> LockdownConn.start_session(conn, "host-1", "buid-1", opaque_creds) end)

      assert {:ok, ss_req_bin} = FakeTransport.peer_recv(endpoint, 5_000)

      assert {:ok, %{"Request" => "StartSession", "HostID" => "host-1", "SystemBUID" => "buid-1"}} =
               LengthFrame.decode_plist(ss_req_bin)

      assert :ok =
               FakeTransport.peer_send(
                 endpoint,
                 length_frame!(%{"SessionID" => "sess-42", "EnableSessionSSL" => true})
               )

      assert :ok = Task.await(ss_task)
      assert_receive {:fake_transport_tls_upgraded, ^sock_id, ^opaque_creds}

      state = :sys.get_state(conn)
      assert state.machine.phase == :session_active
      assert state.machine.session_id == "sess-42"
      assert state.machine.ssl_enabled? == true
      assert state.socket.tls? == true

      # 6. start_service over upgraded TLS socket
      svc_task = Task.async(fn -> LockdownConn.start_service(conn, "com.apple.syslog_relay") end)
      assert {:ok, svc_sock, svc_req_bin} = FakeTransport.peer_recv_socket(endpoint, 5_000)
      assert svc_sock.tls? == true

      assert {:ok, %{"Request" => "StartService", "Service" => "com.apple.syslog_relay"}} =
               LengthFrame.decode_plist(svc_req_bin)

      assert :ok =
               FakeTransport.peer_send(
                 svc_sock,
                 length_frame!(%{"Port" => 51_234, "EnableServiceSSL" => true})
               )

      assert {:ok, %{port: 51_234, ssl?: true}} = Task.await(svc_task)

      # 7. stop_session on a TLS session sends exact SessionID and closes the connection
      stop_task = Task.async(fn -> LockdownConn.stop_session(conn) end)
      assert {:ok, stop_req_bin} = FakeTransport.peer_recv(endpoint, 5_000)

      assert {:ok, %{"Request" => "StopSession", "SessionID" => "sess-42"}} =
               LengthFrame.decode_plist(stop_req_bin)

      assert :ok = FakeTransport.peer_send(endpoint, length_frame!(%{}))
      assert :ok = Task.await(stop_task)
      assert_receive {:fake_transport_closed, ^sock_id}

      assert :sys.get_state(conn).machine.phase == :closed
      assert :sys.get_state(conn).machine.session_id == nil
      assert :sys.get_state(conn).socket == nil

      assert {:error, %Error{reason: :closed}} =
               LockdownConn.start_session(conn, "host-1", "buid-1", opaque_creds)

      # 8. stop/1 terminates the server cleanly
      assert :ok = LockdownConn.stop(conn)
    end

    test "supports StartSession without TLS upgrade (EnableSessionSSL: false)" do
      {:ok, endpoint} = FakeTransport.start_link()

      {:ok, conn} =
        start_attached(
          transport: FakeTransport,
          codec: TupleCodec,
          endpoint: endpoint
        )

      ss_task = Task.async(fn -> LockdownConn.start_session(conn, "h", "b", :opaque) end)

      assert {:ok, {:tuple_frame, %{"Request" => "StartSession"}}} =
               FakeTransport.peer_recv(endpoint, 5_000)

      assert :ok =
               FakeTransport.peer_send(
                 endpoint,
                 {:tuple_frame, %{"SessionID" => "plain-sess", "EnableSessionSSL" => false}}
               )

      assert :ok = Task.await(ss_task)
      state = :sys.get_state(conn)
      assert state.machine.phase == :session_active
      assert state.machine.session_id == "plain-sess"
      assert state.machine.ssl_enabled? == false
      assert state.socket.tls? == false
    end

    test "phase/2 reports the current protocol phase without mutating state or blocking in-flight requests" do
      {:ok, endpoint} = FakeTransport.start_link()

      {:ok, conn} =
        start_attached(
          transport: FakeTransport,
          codec: TupleCodec,
          endpoint: endpoint
        )

      assert {:ok, :connected} == LockdownConn.phase(conn)

      ss_task = Task.async(fn -> LockdownConn.start_session(conn, "h", "b", :creds) end)

      assert {:ok, {:tuple_frame, %{"Request" => "StartSession"}}} =
               FakeTransport.peer_recv(endpoint, 5_000)

      assert {:ok, :starting_session} == LockdownConn.phase(conn)

      assert :ok =
               FakeTransport.peer_send(
                 endpoint,
                 {:tuple_frame, %{"SessionID" => "s1", "EnableSessionSSL" => true}}
               )

      assert :ok == Task.await(ss_task)
      assert {:ok, :session_active} == LockdownConn.phase(conn)

      stop_task = Task.async(fn -> LockdownConn.stop_session(conn) end)

      assert {:ok, {:tuple_frame, %{"Request" => "StopSession", "SessionID" => "s1"}}} =
               FakeTransport.peer_recv(endpoint, 5_000)

      assert {:ok, :stopping} == LockdownConn.phase(conn)

      assert :ok = FakeTransport.peer_send(endpoint, {:tuple_frame, %{}})
      assert :ok == Task.await(stop_task)
      assert {:ok, :closed} == LockdownConn.phase(conn)
    end
  end

  describe "request queueing, TLS failure, and disconnect cleanup" do
    test "serializes queued callers across TLS upgrade and dispatches them over TLS" do
      {:ok, endpoint} = FakeTransport.start_link()

      {:ok, conn} =
        start_attached(
          transport: FakeTransport,
          codec: TupleCodec,
          endpoint: endpoint
        )

      ss_task = Task.async(fn -> LockdownConn.start_session(conn, "h", "b", :creds) end)

      assert {:ok, {:tuple_frame, %{"Request" => "StartSession"}}} =
               FakeTransport.peer_recv(endpoint, 5_000)

      # Queue two concurrent requests in deterministic order while StartSession is in flight
      svc_task = Task.async(fn -> LockdownConn.start_service(conn, "com.apple.afc") end)
      wait_until(fn -> length(:sys.get_state(conn).machine.queue) == 1 end)

      qt_task = Task.async(fn -> LockdownConn.query_type(conn) end)
      wait_until(fn -> length(:sys.get_state(conn).machine.queue) == 2 end)
      assert :empty = FakeTransport.peer_take_sent(endpoint)

      # Complete StartSession with SSL -> upgrades TLS, replies :ok to ss_task, then sends StartService over TLS
      assert :ok =
               FakeTransport.peer_send(
                 endpoint,
                 {:tuple_frame, %{"SessionID" => "s1", "EnableSessionSSL" => true}}
               )

      assert :ok = Task.await(ss_task)

      assert {:ok, tls_sock,
              {:tuple_frame, %{"Request" => "StartService", "Service" => "com.apple.afc"}}} =
               FakeTransport.peer_recv_socket(endpoint, 5_000)

      assert tls_sock.tls? == true

      # Complete StartService -> drains QueryType next
      assert :ok =
               FakeTransport.peer_send(
                 tls_sock,
                 {:tuple_frame, %{"Port" => 62_000, "EnableServiceSSL" => false}}
               )

      assert {:ok, %{port: 62_000, ssl?: false}} = Task.await(svc_task)

      assert {:ok, {:tuple_frame, %{"Request" => "QueryType"}}} =
               FakeTransport.peer_recv(endpoint, 5_000)

      assert :ok =
               FakeTransport.peer_send(
                 tls_sock,
                 {:tuple_frame, %{"Type" => "com.apple.mobile.lockdown"}}
               )

      assert {:ok, "com.apple.mobile.lockdown"} = Task.await(qt_task)
      assert :sys.get_state(conn).machine.pending == nil
      assert :sys.get_state(conn).machine.queue == []
    end

    test "fails pending and all queued callers cleanly when TLS upgrade fails" do
      {:ok, endpoint} = FakeTransport.start_link(tls_result: {:error, :tls_alert_bad_cert})

      {:ok, conn} =
        start_attached(
          transport: FakeTransport,
          codec: TupleCodec,
          endpoint: endpoint
        )

      ss_task = Task.async(fn -> LockdownConn.start_session(conn, "h", "b", :creds) end)
      assert {:ok, _} = FakeTransport.peer_recv(endpoint, 5_000)

      queued_task = Task.async(fn -> LockdownConn.start_service(conn, "com.apple.afc") end)
      wait_until(fn -> length(:sys.get_state(conn).machine.queue) == 1 end)

      assert :ok =
               FakeTransport.peer_send(
                 endpoint,
                 {:tuple_frame, %{"SessionID" => "s1", "EnableSessionSSL" => true}}
               )

      assert {:error, %Error{reason: :tls_failed, detail: :tls_alert_bad_cert}} =
               Task.await(ss_task)

      assert {:error, %Error{reason: :tls_failed, detail: :tls_alert_bad_cert}} =
               Task.await(queued_task)

      state = :sys.get_state(conn)
      assert state.machine.phase == :closed
      assert state.machine.pending == nil
      assert state.machine.queue == []
      assert state.socket == nil

      # Subsequent calls fail immediately with :closed
      assert {:error, %Error{reason: :closed}} = LockdownConn.query_type(conn)
    end

    test "fails pending and queued callers on peer close and transport error" do
      # 1. Peer close
      {:ok, ep1} = FakeTransport.start_link()

      {:ok, c1} =
        start_attached(transport: FakeTransport, codec: TupleCodec, endpoint: ep1)

      t1 = Task.async(fn -> LockdownConn.query_type(c1) end)
      assert {:ok, _} = FakeTransport.peer_recv(ep1, 5_000)
      t2 = Task.async(fn -> LockdownConn.get_value(c1, key: "DeviceName") end)
      wait_until(fn -> length(:sys.get_state(c1).machine.queue) == 1 end)

      assert :ok = FakeTransport.peer_close(ep1)
      assert {:error, %Error{reason: :closed}} = Task.await(t1)
      assert {:error, %Error{reason: :closed}} = Task.await(t2)
      assert :sys.get_state(c1).machine.phase == :closed
      assert :sys.get_state(c1).socket == nil

      # 2. Transport error
      {:ok, ep2} = FakeTransport.start_link()

      {:ok, c2} =
        start_attached(transport: FakeTransport, codec: TupleCodec, endpoint: ep2)

      t3 = Task.async(fn -> LockdownConn.query_type(c2) end)
      assert {:ok, _} = FakeTransport.peer_recv(ep2, 5_000)
      assert :ok = FakeTransport.peer_error(ep2, :econnreset)
      assert {:error, %Error{reason: :transport_error, detail: :econnreset}} = Task.await(t3)
      assert :sys.get_state(c2).machine.phase == :closed
    end

    test "deducts mailbox and queue time, skipping expired calls even ahead of timer delivery" do
      {:ok, ep} = FakeTransport.start_link()

      {:ok, conn} =
        start_attached(
          transport: TimedFakeTransport,
          codec: TupleCodec,
          endpoint: {ep, self(), :ok}
        )

      :ok = :sys.suspend(conn)
      assert {:error, %Error{reason: :timeout}} = LockdownConn.query_type(conn, 25)
      first = Task.async(fn -> LockdownConn.query_type(conn, 5_000) end)
      wait_for_queue(conn, 2)
      Process.sleep(30)
      :ok = :sys.resume(conn)
      assert_receive {:send_called, immediate}, 5_000
      assert immediate in 1..4_980

      assert {:ok, {:tuple_frame, %{"Request" => "QueryType"}}} =
               FakeTransport.peer_recv(ep, 5_000)

      expired = Task.async(fn -> LockdownConn.start_session(conn, "h", "b", :creds, 400) end)
      wait_until(fn -> length(:sys.get_state(conn).machine.queue) == 1 end)
      next = Task.async(fn -> LockdownConn.get_value(conn, [], 5_000) end)
      wait_until(fn -> length(:sys.get_state(conn).machine.queue) == 2 end)
      :ok = :sys.suspend(conn)
      :ok = FakeTransport.peer_send(ep, {:tuple_frame, %{"Type" => "lockdown"}})
      resume_after_queued_expiry(conn, expired)

      assert {:ok, "lockdown"} = Task.await(first)
      assert_receive {:send_called, queued}, 5_000
      assert queued in 1..4_900

      assert {:ok, {:tuple_frame, %{"Request" => "GetValue"}}} =
               FakeTransport.peer_recv(ep, 5_000)

      :ok = FakeTransport.peer_send(ep, {:tuple_frame, %{"Value" => 42}})
      assert {:ok, 42} = Task.await(next)
      assert {:ok, :connected} = LockdownConn.phase(conn)
    end

    test "expiry during encoding rolls back an unsent StartSession and allows reuse" do
      {:ok, ep} = FakeTransport.start_link()

      {:ok, conn} =
        start_attached(
          transport: TimedFakeTransport,
          codec: GatedCodec,
          endpoint: {ep, self(), :ok}
        )

      parent = self()
      task = Task.async(fn -> LockdownConn.start_session(conn, parent, "b", :creds, 400) end)
      assert_receive :encoding, 5_000
      assert {:error, %Error{reason: :timeout}} = Task.await(task)
      send(conn, :finish_encoding)
      assert {:ok, :connected} = LockdownConn.phase(conn)
      refute_received {:send_called, _}

      next = Task.async(fn -> LockdownConn.query_type(conn, :infinity) end)
      assert_receive {:send_called, :infinity}, 5_000

      assert {:ok, {:tuple_frame, %{"Request" => "QueryType"}}} =
               FakeTransport.peer_recv(ep, 5_000)

      :ok = FakeTransport.peer_send(ep, {:tuple_frame, %{"Type" => "lockdown"}})
      assert {:ok, "lockdown"} = Task.await(next)
    end

    test "a stalled finite write times out and closes the stream before another call can write" do
      {:ok, ep} = FakeTransport.start_link(notify: self())

      {:ok, conn} =
        start_attached(
          transport: TimedFakeTransport,
          codec: TupleCodec,
          endpoint: {ep, self(), :stall}
        )

      assert_receive {:fake_transport_connected, sock}
      first = Task.async(fn -> LockdownConn.get_value(conn, [], :infinity) end)
      assert_receive {:send_called, :infinity}, 5_000
      assert {:ok, _} = FakeTransport.peer_recv(ep, 5_000)
      task = Task.async(fn -> LockdownConn.query_type(conn, 500) end)
      wait_until(fn -> length(:sys.get_state(conn).machine.queue) == 1 end)
      next = Task.async(fn -> LockdownConn.query_type(conn, :infinity) end)
      wait_until(fn -> length(:sys.get_state(conn).machine.queue) == 2 end)
      :ok = FakeTransport.peer_send(ep, {:tuple_frame, %{"Value" => 42}})
      assert {:ok, 42} = Task.await(first)
      assert_receive {:send_called, budget}, 5_000
      assert budget in 1..500
      assert {:error, %Error{reason: :timeout}} = Task.await(task, 2_000)
      assert {:error, %Error{reason: :closed}} = Task.await(next, 2_000)
      assert_receive {:fake_transport_closed, ^sock}, 2_000
      refute_received {:send_called, _}
      assert {:ok, :closed} = LockdownConn.phase(conn)
    end

    test "a late successful write closes without assigning its buffered response to a waiter" do
      {:ok, ep} = FakeTransport.start_link(notify: self())

      {:ok, conn} =
        start_attached(
          transport: TimedFakeTransport,
          codec: TupleCodec,
          endpoint: {ep, self(), :late}
        )

      assert_receive {:fake_transport_connected, sock}
      first = Task.async(fn -> LockdownConn.query_type(conn, 400) end)
      assert {:ok, _} = FakeTransport.peer_recv(ep, 5_000)
      # Queue a phase check before both the response and the timeout. Only
      # the post-send deadline check can close the stream before this call.
      probe = :gen_server.send_request(conn, :phase)
      :ok = FakeTransport.peer_send(ep, {:tuple_frame, %{"Type" => "late"}})
      next = Task.async(fn -> LockdownConn.query_type(conn, :infinity) end)
      assert {:error, %Error{reason: :timeout}} = Task.await(first)
      {:messages, [{:"$gen_call", _, :phase} | _]} = Process.info(conn, :messages)
      send(conn, :resume_write)
      assert {:reply, {:ok, :closed}} = :gen_server.wait_response(probe, 2_000)
      assert_receive {:fake_transport_closed, ^sock}, 2_000
      assert {:error, %Error{reason: :closed}} = Task.await(next, 2_000)
    end

    test "an unsent StopSession leaves the queued service on the active session" do
      {:ok, ep} = FakeTransport.start_link()
      {:ok, conn} = start_attached(transport: FakeTransport, codec: TupleCodec, endpoint: ep)
      start = Task.async(fn -> LockdownConn.start_session(conn, "h", "b", :creds) end)
      assert {:ok, _} = FakeTransport.peer_recv(ep, 5_000)

      :ok =
        FakeTransport.peer_send(
          ep,
          {:tuple_frame, %{"SessionID" => "sid", "EnableSessionSSL" => true}}
        )

      assert :ok = Task.await(start)

      first = Task.async(fn -> LockdownConn.query_type(conn) end)
      assert {:ok, _} = FakeTransport.peer_recv(ep, 5_000)
      stop = Task.async(fn -> LockdownConn.stop_session(conn, 400) end)
      wait_until(fn -> length(:sys.get_state(conn).machine.queue) == 1 end)
      service = Task.async(fn -> LockdownConn.start_service(conn, "svc") end)
      wait_until(fn -> length(:sys.get_state(conn).machine.queue) == 2 end)
      :ok = :sys.suspend(conn)
      :ok = FakeTransport.peer_send(ep, {:tuple_frame, %{"Type" => "lockdown"}})
      resume_after_queued_expiry(conn, stop)
      assert {:ok, "lockdown"} = Task.await(first)

      assert {:ok, {:tuple_frame, %{"Request" => "StartService"}}} =
               FakeTransport.peer_recv(ep, 5_000)

      :ok = FakeTransport.peer_send(ep, {:tuple_frame, %{"Port" => 1234}})
      assert {:ok, %{port: 1234}} = Task.await(service)
      assert {:ok, :session_active} = LockdownConn.phase(conn)
    end

    test "enforces request deadlines for queued and in-flight calls" do
      {:ok, endpoint} = FakeTransport.start_link()

      {:ok, conn} =
        start_attached(
          transport: FakeTransport,
          codec: TupleCodec,
          endpoint: endpoint
        )

      # 1. Queued caller times out without closing stream or hitting the wire
      t1 = Task.async(fn -> LockdownConn.query_type(conn, 5_000) end)

      assert {:ok, {:tuple_frame, %{"Request" => "QueryType"}}} =
               FakeTransport.peer_recv(endpoint, 5_000)

      t2 = Task.async(fn -> LockdownConn.get_value(conn, [key: "DeviceName"], 25) end)
      assert {:error, %Error{reason: :timeout}} = Task.await(t2, 5_000)

      wait_until(fn -> :sys.get_state(conn).machine.queue == [] end)

      assert :ok =
               FakeTransport.peer_send(
                 endpoint,
                 {:tuple_frame, %{"Type" => "com.apple.mobile.lockdown"}}
               )

      assert {:ok, "com.apple.mobile.lockdown"} = Task.await(t1)
      assert :empty = FakeTransport.peer_take_sent(endpoint)

      # 2. In-flight caller timeout closes the stream and drains queued callers with :closed
      parent = self()

      t4 =
        Task.async(fn ->
          send(parent, :t4_ready)
          receive do: (:go -> :ok)
          LockdownConn.get_value(conn, [key: "ProductVersion"], 5_000)
        end)

      assert_receive :t4_ready, 5_000

      t3 = Task.async(fn -> LockdownConn.query_type(conn, 400) end)

      assert {:ok, {:tuple_frame, %{"Request" => "QueryType"}}} =
               FakeTransport.peer_recv(endpoint, 5_000)

      send(t4.pid, :go)
      wait_until(fn -> length(:sys.get_state(conn).machine.queue) == 1 end)

      assert {:error, %Error{reason: :timeout}} = Task.await(t3, 5_000)
      assert {:error, %Error{reason: :closed}} = Task.await(t4, 5_000)

      state = :sys.get_state(conn)
      assert state.machine.phase == :closed
      assert state.socket == nil
      assert state.timers == []
      assert :empty = FakeTransport.peer_take_sent(endpoint)
    end

    test "passes remaining StartSession budget to upgrade_tls/3 and preserves :infinity timeout" do
      # 1. Finite StartSession timeout passes positive remaining budget <= timeout,
      #    and a handshake timeout closes the socket and drains queued callers.
      {:ok, ep1} = FakeTransport.start_link(notify: self())

      {:ok, c1} =
        start_attached(
          transport: TimedFakeTransport,
          codec: TupleCodec,
          endpoint: {ep1, self(), :timeout}
        )

      assert_receive {:fake_transport_connected, sock1}

      ss1 = Task.async(fn -> LockdownConn.start_session(c1, "h", "b", :creds, 500) end)
      assert {:ok, _} = FakeTransport.peer_recv(ep1, 5_000)

      q1 = Task.async(fn -> LockdownConn.start_service(c1, "com.apple.afc", 5_000) end)
      wait_until(fn -> length(:sys.get_state(c1).machine.queue) == 1 end)

      assert :ok =
               FakeTransport.peer_send(
                 ep1,
                 {:tuple_frame, %{"SessionID" => "s1", "EnableSessionSSL" => true}}
               )

      assert_receive {:upgrade_tls_called, budget}, 5_000
      assert is_integer(budget) and budget > 0 and budget <= 500

      assert {:error, %Error{reason: :timeout}} = Task.await(ss1, 5_000)
      assert {:error, %Error{reason: :closed}} = Task.await(q1, 5_000)
      assert_receive {:fake_transport_closed, ^sock1}, 5_000

      state1 = :sys.get_state(c1)
      assert state1.machine.phase == :closed
      assert state1.machine.session_id == nil
      assert state1.socket == nil
      assert state1.timers == []

      # 2. :infinity StartSession timeout passes :infinity and activates the session normally.
      {:ok, ep2} = FakeTransport.start_link(notify: self())

      {:ok, c2} =
        start_attached(
          transport: TimedFakeTransport,
          codec: TupleCodec,
          endpoint: {ep2, self(), :ok}
        )

      assert_receive {:fake_transport_connected, _sock2}

      ss2 = Task.async(fn -> LockdownConn.start_session(c2, "h", "b", :creds, :infinity) end)
      assert {:ok, _} = FakeTransport.peer_recv(ep2, 5_000)

      assert :ok =
               FakeTransport.peer_send(
                 ep2,
                 {:tuple_frame, %{"SessionID" => "s2", "EnableSessionSSL" => true}}
               )

      assert_receive {:upgrade_tls_called, :infinity}, 5_000
      assert :ok = Task.await(ss2, 5_000)

      state2 = :sys.get_state(c2)
      assert state2.machine.phase == :session_active
      assert state2.machine.session_id == "s2"
      assert state2.machine.ssl_enabled? == true
    end

    test "expiry between the StartSession response and TLS continuation skips the handshake" do
      {:ok, ep} = FakeTransport.start_link(notify: self())

      {:ok, conn} =
        start_attached(
          transport: TimedFakeTransport,
          timer: ExpireOnUpgrade,
          codec: TupleCodec,
          endpoint: {ep, self(), :ok}
        )

      assert_receive {:fake_transport_connected, sock}
      task = Task.async(fn -> LockdownConn.start_session(conn, "h", "b", :creds) end)
      assert {:ok, _} = FakeTransport.peer_recv(ep, 5_000)

      :ok =
        FakeTransport.peer_send(
          ep,
          {:tuple_frame, %{"SessionID" => "sid", "EnableSessionSSL" => true}}
        )

      assert {:error, %Error{reason: :timeout}} = Task.await(task)
      assert_receive {:fake_transport_closed, ^sock}, 2_000
      refute_received {:upgrade_tls_called, _}
    end

    test "an expired StartSession response closes even ahead of the timer message" do
      {:ok, endpoint} = FakeTransport.start_link(notify: self())

      {:ok, conn} =
        start_attached(
          transport: TimedFakeTransport,
          codec: TupleCodec,
          endpoint: {endpoint, self(), :ok}
        )

      assert_receive {:fake_transport_connected, sock_id}

      parent = self()

      queued_task =
        Task.async(fn ->
          send(parent, :queued_ready)
          receive do: (:go -> :ok)
          LockdownConn.start_service(conn, "com.apple.afc", 5_000)
        end)

      assert_receive :queued_ready, 5_000

      ss_task = Task.async(fn -> LockdownConn.start_session(conn, "h", "b", :creds, 400) end)
      assert {:ok, _} = FakeTransport.peer_recv(endpoint, 5_000)

      send(queued_task.pid, :go)
      wait_until(fn -> length(:sys.get_state(conn).machine.queue) == 1 end)

      # Hold the response in the mailbox until its deadline passes.
      :ok = :sys.suspend(conn)

      assert :ok =
               FakeTransport.peer_send(
                 endpoint,
                 {:tuple_frame, %{"SessionID" => "s-exp", "EnableSessionSSL" => true}}
               )

      assert {:error, %Error{reason: :timeout}} = Task.await(ss_task, 5_000)

      wait_until(fn ->
        {:messages, msgs} = Process.info(conn, :messages)
        Enum.any?(msgs, &match?({:request_timeout, _}, &1))
      end)

      # The frame handler itself must notice expiry before the timeout message runs.
      {:messages, msgs} = Process.info(conn, :messages)
      refute match?([{:request_timeout, _} | _], msgs)

      :ok = :sys.resume(conn)

      assert {:error, %Error{reason: :closed}} = Task.await(queued_task, 5_000)
      assert_receive {:fake_transport_closed, ^sock_id}, 5_000
      refute_received {:upgrade_tls_called, _}

      state = :sys.get_state(conn)
      assert state.machine.phase == :closed
      assert state.machine.session_id == nil
      assert state.machine.ssl_enabled? == false
      assert state.socket == nil
      assert state.timers == []
      assert :empty = FakeTransport.peer_take_sent(endpoint)
    end

    test "does not activate session when a timeout-ignoring handshake completes past the finite deadline" do
      {:ok, endpoint} = FakeTransport.start_link(notify: self())

      {:ok, conn} =
        start_attached(
          transport: SlowUpgradeTransport,
          codec: TupleCodec,
          endpoint: {endpoint, self()}
        )

      assert_receive {:fake_transport_connected, sock_id}

      parent = self()

      queued_task =
        Task.async(fn ->
          send(parent, :queued_ready)
          receive do: (:go -> :ok)
          LockdownConn.start_service(conn, "com.apple.afc", 5_000)
        end)

      assert_receive :queued_ready, 5_000

      ss_task = Task.async(fn -> LockdownConn.start_session(conn, "h", "b", :creds, 400) end)
      assert {:ok, _} = FakeTransport.peer_recv(endpoint, 5_000)

      send(queued_task.pid, :go)
      wait_until(fn -> length(:sys.get_state(conn).machine.queue) == 1 end)

      assert :ok =
               FakeTransport.peer_send(
                 endpoint,
                 {:tuple_frame, %{"SessionID" => "s-late", "EnableSessionSSL" => true}}
               )

      assert_receive {:upgrade_started, conn_pid}, 5_000
      assert {:error, %Error{reason: :timeout}} = Task.await(ss_task, 5_000)

      wait_until(fn ->
        {:messages, msgs} = Process.info(conn, :messages)
        Enum.any?(msgs, &match?({:request_timeout, _}, &1))
      end)

      send(conn_pid, :finish_upgrade)

      assert {:error, %Error{reason: :closed}} = Task.await(queued_task, 5_000)
      assert_receive {:fake_transport_closed, ^sock_id}, 5_000

      state = :sys.get_state(conn)
      assert state.machine.phase == :closed
      assert state.machine.session_id == nil
      assert state.machine.ssl_enabled? == false
      assert state.socket == nil
      assert state.timers == []
      assert :empty = FakeTransport.peer_take_sent(endpoint)
    end
  end

  describe "attach/3, framing errors, and option validation" do
    test "attach/3 with controlling_process handoff" do
      {:ok, ep} = FakeTransport.start_link()
      {:ok, sock} = FakeTransport.connect(ep, :infinity)
      {:ok, conn} = LockdownConn.start_link(transport: FakeTransport, codec: TupleCodec)

      assert {:error, %Error{reason: :invalid_state, detail: :not_connected}} =
               LockdownConn.query_type(conn)

      assert :ok = FakeTransport.controlling_process(sock, conn)
      assert :ok = LockdownConn.attach(conn, sock)

      assert {:error, %Error{reason: :invalid_state, detail: :connected}} =
               LockdownConn.attach(conn, sock)

      task = Task.async(fn -> LockdownConn.query_type(conn) end)
      assert {:ok, _} = FakeTransport.peer_recv(ep, 5_000)
      assert :ok = FakeTransport.peer_send(ep, {:tuple_frame, %{"Type" => "handoff"}})
      assert {:ok, "handoff"} = Task.await(task)
    end

    test ":opener exiting before attach/3 stops the unattached conn" do
      opener = spawn(fn -> receive do: (:stop -> :ok) end)

      {:ok, conn} =
        LockdownConn.start_link(transport: FakeTransport, codec: TupleCodec, opener: opener)

      Process.flag(:trap_exit, true)
      send(opener, :stop)
      assert_receive {:EXIT, ^conn, :normal}, 5_000
    end

    test ":opener exiting after attach/3 leaves the conn running" do
      {:ok, ep} = FakeTransport.start_link()
      {:ok, sock} = FakeTransport.connect(ep, :infinity)
      opener = spawn(fn -> receive do: (:stop -> :ok) end)

      {:ok, conn} =
        LockdownConn.start_link(transport: FakeTransport, codec: TupleCodec, opener: opener)

      assert :ok = FakeTransport.controlling_process(sock, conn)
      assert :ok = LockdownConn.attach(conn, sock)

      opener_mon = Process.monitor(opener)
      send(opener, :stop)
      assert_receive {:DOWN, ^opener_mon, :process, ^opener, :normal}, 5_000

      task = Task.async(fn -> LockdownConn.query_type(conn) end)
      assert {:ok, _} = FakeTransport.peer_recv(ep, 5_000)
      assert :ok = FakeTransport.peer_send(ep, {:tuple_frame, %{"Type" => "still-here"}})
      assert {:ok, "still-here"} = Task.await(task)
    end

    test "attach/3 queued before the :opener's exit closes the socket and stops" do
      {:ok, ep} = FakeTransport.start_link(notify: self())
      {:ok, sock} = FakeTransport.connect(ep, :infinity)
      opener = spawn(fn -> receive do: (:stop -> :ok) end)

      {:ok, conn} =
        LockdownConn.start_link(transport: FakeTransport, codec: TupleCodec, opener: opener)

      Process.unlink(conn)
      assert :ok = FakeTransport.controlling_process(sock, conn)
      conn_mon = Process.monitor(conn)

      # Queue attach/3 ahead of the opener's :DOWN.
      :ok = :sys.suspend(conn)
      task = Task.async(fn -> LockdownConn.attach(conn, sock) end)
      wait_for_queue(conn, 1)

      opener_mon = Process.monitor(opener)
      send(opener, :stop)
      assert_receive {:DOWN, ^opener_mon, :process, ^opener, :normal}, 5_000
      wait_for_queue(conn, 2)
      :ok = :sys.resume(conn)

      assert {:error, %Error{reason: :closed}} = Task.await(task)
      assert_receive {:DOWN, ^conn_mon, :process, ^conn, :normal}, 5_000
      assert_receive {:fake_transport_closed, _id}, 5_000
    end

    test "rejects trailing plaintext on TLS upgrade, and handles decode errors" do
      # 1. Trailing plaintext frame coalesced after StartSession SSL response closes with :frame_during_tls_upgrade
      {:ok, ep1} = FakeTransport.start_link()

      {:ok, c1} =
        start_attached(
          transport: FakeTransport,
          codec: Length,
          endpoint: ep1
        )

      ss_task = Task.async(fn -> LockdownConn.start_session(c1, "h", "b", :creds) end)
      assert {:ok, _} = FakeTransport.peer_recv(ep1, 5_000)

      coalesced =
        length_frame!(%{"SessionID" => "s1", "EnableSessionSSL" => true}) <>
          length_frame!(%{"Type" => "unexpected-plaintext"})

      assert :ok = FakeTransport.peer_send(ep1, coalesced)

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_during_tls_upgrade}} =
               Task.await(ss_task)

      assert :sys.get_state(c1).machine.phase == :closed

      # 2. Malformed plist payload fails pending caller with :invalid_frame
      {:ok, ep2} = FakeTransport.start_link()
      {:ok, c2} = start_attached(transport: FakeTransport, codec: Length, endpoint: ep2)

      qt_task = Task.async(fn -> LockdownConn.query_type(c2) end)
      assert {:ok, _} = FakeTransport.peer_recv(ep2, 5_000)
      {:ok, bad_frame} = LengthFrame.encode_raw("not a valid plist")
      assert :ok = FakeTransport.peer_send(ep2, bad_frame)

      assert {:error, %Error{reason: :invalid_frame, detail: {:plist_decode, _}}} =
               Task.await(qt_task)

      assert :sys.get_state(c2).machine.phase == :closed

      # 3. Non-map decoded plist fails pending caller instead of hanging
      {:ok, ep3} = FakeTransport.start_link()

      {:ok, c3} =
        start_attached(transport: FakeTransport, codec: TupleCodec, endpoint: ep3)

      qt3 = Task.async(fn -> LockdownConn.query_type(c3) end)
      assert {:ok, _} = FakeTransport.peer_recv(ep3, 5_000)
      assert :ok = FakeTransport.peer_send(ep3, {:tuple_frame, ["not", "a", "map"]})

      assert {:error, %Error{reason: :invalid_frame, detail: :expected_map_frame}} =
               Task.await(qt3)

      assert :sys.get_state(c3).machine.phase == :closed

      # 4. Coalesced extra frame predating a queued request is rejected before advancing queue
      {:ok, ep4} = FakeTransport.start_link()
      {:ok, c4} = start_attached(transport: FakeTransport, codec: Length, endpoint: ep4)

      qt4 = Task.async(fn -> LockdownConn.query_type(c4) end)
      assert {:ok, _} = FakeTransport.peer_recv(ep4, 5_000)

      gv4 = Task.async(fn -> LockdownConn.get_value(c4, key: "DeviceName") end)
      wait_until(fn -> length(:sys.get_state(c4).machine.queue) == 1 end)

      extra_frames =
        length_frame!(%{"Type" => "com.apple.mobile.lockdown"}) <>
          length_frame!(%{"Value" => "spoofed-early-reply"})

      assert :ok = FakeTransport.peer_send(ep4, extra_frames)

      assert {:error, %Error{reason: :invalid_frame, detail: :unexpected_trailing_data}} =
               Task.await(qt4)

      assert {:error, %Error{reason: :invalid_frame, detail: :unexpected_trailing_data}} =
               Task.await(gv4)

      assert :empty = FakeTransport.peer_take_sent(ep4)
      assert :sys.get_state(c4).machine.phase == :closed

      # 5. StartSession SSL response followed by an oversized trailing header (e.g. TLS record bytes)
      #    reports :frame_during_tls_upgrade rather than discarding the prefix frame
      {:ok, ep5} = FakeTransport.start_link()

      {:ok, c5} =
        start_attached(
          transport: FakeTransport,
          codec: Length,
          endpoint: ep5,
          max_frame_size: 4096
        )

      ss5 = Task.async(fn -> LockdownConn.start_session(c5, "h", "b", :creds) end)
      assert {:ok, _} = FakeTransport.peer_recv(ep5, 5_000)

      oversized_trailing_header = <<0x16, 0x03, 0x03, 0x00, 0x20>>

      assert :ok =
               FakeTransport.peer_send(
                 ep5,
                 length_frame!(%{"SessionID" => "s5", "EnableSessionSSL" => true}) <>
                   oversized_trailing_header
               )

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_during_tls_upgrade}} =
               Task.await(ss5)

      assert :sys.get_state(c5).machine.phase == :closed

      # 6. Response frame followed by an oversized trailing header rejects pending and queued callers
      #    with :unexpected_trailing_data without sending the queued request
      {:ok, ep6} = FakeTransport.start_link()

      {:ok, c6} =
        start_attached(
          transport: FakeTransport,
          codec: Length,
          endpoint: ep6,
          max_frame_size: 4096
        )

      qt6 = Task.async(fn -> LockdownConn.query_type(c6) end)
      assert {:ok, _} = FakeTransport.peer_recv(ep6, 5_000)

      gv6 = Task.async(fn -> LockdownConn.get_value(c6, key: "DeviceName") end)
      wait_until(fn -> length(:sys.get_state(c6).machine.queue) == 1 end)

      assert :ok =
               FakeTransport.peer_send(
                 ep6,
                 length_frame!(%{"Type" => "com.apple.mobile.lockdown"}) <>
                   oversized_trailing_header
               )

      assert {:error, %Error{reason: :invalid_frame, detail: :unexpected_trailing_data}} =
               Task.await(qt6)

      assert {:error, %Error{reason: :invalid_frame, detail: :unexpected_trailing_data}} =
               Task.await(gv6)

      assert :empty = FakeTransport.peer_take_sent(ep6)
      assert :sys.get_state(c6).machine.phase == :closed

      # 7. Oversized header on the first frame itself surfaces :frame_too_large
      {:ok, ep7} = FakeTransport.start_link()

      {:ok, c7} =
        start_attached(
          transport: FakeTransport,
          codec: Length,
          endpoint: ep7,
          max_frame_size: 4096
        )

      qt7 = Task.async(fn -> LockdownConn.query_type(c7) end)
      assert {:ok, _} = FakeTransport.peer_recv(ep7, 5_000)
      assert :ok = FakeTransport.peer_send(ep7, oversized_trailing_header)

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               Task.await(qt7)

      assert :sys.get_state(c7).machine.phase == :closed
    end

    test "rejects unsolicited binary input while idle while keeping empty binary chunks benign" do
      # 1. Empty binary chunk while idle re-arms cleanly and leaves the connection usable
      {:ok, ep1} = FakeTransport.start_link(notify: self())
      {:ok, c1} = start_attached(transport: FakeTransport, codec: Length, endpoint: ep1)
      assert_receive {:fake_transport_connected, sock1}

      assert :ok = FakeTransport.peer_send(ep1, <<>>)
      assert {:ok, :connected} = LockdownConn.phase(c1)

      qt1 = Task.async(fn -> LockdownConn.query_type(c1) end)
      assert {:ok, _} = FakeTransport.peer_recv(ep1, 200)

      assert :ok =
               FakeTransport.peer_send(
                 ep1,
                 length_frame!(%{"Type" => "com.apple.mobile.lockdown"})
               )

      assert {:ok, "com.apple.mobile.lockdown"} = Task.await(qt1)

      # 2. Partial unsolicited binary frame while idle closes immediately rather than
      #    retaining bytes across a subsequent request boundary
      spoofed = length_frame!(%{"Type" => "spoofed-unsolicited"})
      <<partial::binary-size(6), _rest::binary>> = spoofed
      assert :ok = FakeTransport.peer_send(ep1, partial)
      assert_receive {:fake_transport_closed, ^sock1}

      state1 = :sys.get_state(c1)
      assert state1.machine.phase == :closed
      assert state1.socket == nil
      refute Length.buffered?(state1.codec_state)

      assert {:error, %Error{reason: :closed}} = LockdownConn.query_type(c1)
      assert :empty = FakeTransport.peer_take_sent(ep1)

      # 3. Complete unsolicited binary frame while idle also closes immediately
      {:ok, ep2} = FakeTransport.start_link(notify: self())
      {:ok, c2} = start_attached(transport: FakeTransport, codec: Length, endpoint: ep2)
      assert_receive {:fake_transport_connected, sock2}

      assert :ok = FakeTransport.peer_send(ep2, spoofed)
      assert_receive {:fake_transport_closed, ^sock2}

      state2 = :sys.get_state(c2)
      assert state2.machine.phase == :closed
      assert state2.socket == nil
      refute Length.buffered?(state2.codec_state)

      assert {:error, %Error{reason: :closed}} = LockdownConn.query_type(c2)
      assert :empty = FakeTransport.peer_take_sent(ep2)
    end

    test "stop/2 replies :closed to pending and queued callers before exiting" do
      {:ok, endpoint} = FakeTransport.start_link(notify: self())

      {:ok, conn} =
        start_attached(
          transport: FakeTransport,
          codec: TupleCodec,
          endpoint: endpoint
        )

      assert_receive {:fake_transport_connected, sock_id}

      pending_task = Task.async(fn -> LockdownConn.query_type(conn) end)

      assert {:ok, {:tuple_frame, %{"Request" => "QueryType"}}} =
               FakeTransport.peer_recv(endpoint, 5_000)

      queued_task = Task.async(fn -> LockdownConn.get_value(conn, key: "DeviceName") end)
      wait_until(fn -> length(:sys.get_state(conn).machine.queue) == 1 end)

      assert :ok = LockdownConn.stop(conn)
      assert_receive {:fake_transport_closed, ^sock_id}
      refute Process.alive?(conn)

      assert {:error, %Error{reason: :closed}} = Task.await(pending_task)
      assert {:error, %Error{reason: :closed}} = Task.await(queued_task)
    end

    test "validates startup options and ignores foreign messages" do
      Process.flag(:trap_exit, true)

      assert {:error, %Error{reason: :invalid_option, detail: {:transport, nil}}} =
               LockdownConn.start_link([])

      assert {:error, %Error{reason: :invalid_option, detail: {:max_frame_size, -1}}} =
               LockdownConn.start_link(transport: FakeTransport, max_frame_size: -1)

      assert {:error, %Error{reason: :invalid_option, detail: {:max_frame_size, 0x1_0000_0000}}} =
               LockdownConn.start_link(transport: FakeTransport, max_frame_size: 0x1_0000_0000)

      {:ok, ep} = FakeTransport.start_link()

      {:ok, conn} =
        start_attached(transport: FakeTransport, codec: TupleCodec, endpoint: ep)

      send(conn, :unrelated_message)
      assert :sys.get_state(conn).machine.phase == :connected
    end

    test "honors :max_frame_size above 16 MiB in the default Codec.Length" do
      max_limit = 17 * 1024 * 1024
      {:ok, endpoint} = FakeTransport.start_link()

      {:ok, conn} =
        start_attached(
          transport: FakeTransport,
          endpoint: endpoint,
          max_frame_size: max_limit
        )

      blob_bytes = :binary.copy(<<0>>, 16 * 1024 * 1024 + 1024)
      blob = %Pealist.Data{bytes: blob_bytes}
      {:ok, bplist} = Pealist.encode_binary(%{"Value" => blob})
      {:ok, large_frame} = LengthFrame.encode_raw(bplist, max_limit)
      assert byte_size(bplist) > 16 * 1024 * 1024

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               LengthFrame.decode_plist(large_frame)

      gv_task = Task.async(fn -> LockdownConn.get_value(conn, key: "LargeBlob") end)
      assert {:ok, _req_bin} = FakeTransport.peer_recv(endpoint, 5_000)
      assert :ok = FakeTransport.peer_send(endpoint, large_frame)

      assert {:ok, %Pealist.Data{bytes: ^blob_bytes}} = Task.await(gv_task, 5_000)
      assert :ok = LockdownConn.stop(conn)
    end
  end

  defp wait_until(pred), do: Sync.wait_until(pred)
end
