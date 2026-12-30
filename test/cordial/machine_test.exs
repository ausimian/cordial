defmodule Cordial.MachineTest do
  use ExUnit.Case, async: true

  alias Cordial.{Device, Error}
  alias Cordial.Machine.{DeviceRegistry, Lockdown, Syslog}

  describe "DeviceRegistry" do
    test "tracks attach, lookup, and detach returning removed device" do
      reg = DeviceRegistry.new()

      attach_ev = %{
        "MessageType" => "Attached",
        "DeviceID" => 3,
        "Properties" => %{"SerialNumber" => "UDID-3", "ConnectionType" => "USB"}
      }

      {:attached, %Device{id: 3, udid: "UDID-3"} = dev, reg} =
        DeviceRegistry.apply_event(reg, attach_ev)

      assert {:ok, ^dev} = DeviceRegistry.get(reg, 3)
      assert {:ok, ^dev} = DeviceRegistry.find_by_udid(reg, "UDID-3")
      assert DeviceRegistry.list(reg) == [dev]

      {:detached, ^dev, reg} =
        DeviceRegistry.apply_event(reg, %{"MessageType" => "Detached", "DeviceID" => 3})

      assert :error = DeviceRegistry.get(reg, 3)
      assert :error = DeviceRegistry.find_by_udid(reg, "UDID-3")

      assert {:detached, nil, ^reg} =
               DeviceRegistry.apply_event(reg, %{"MessageType" => "Detached", "DeviceID" => 999})
    end
  end

  describe "Lockdown" do
    test "rejects start_service when unauthenticated without sending" do
      m = Lockdown.new()

      {m2, [{:reply, :c1, {:error, %Error{reason: :not_authenticated}}}]} =
        Lockdown.step(m, {:call, :c1, {:start_service, "com.apple.afc"}})

      assert m2 == m
    end

    test "StartService rejects malformed ports and dispatches the next caller" do
      active = %Lockdown{phase: :session_active, session_id: "sid"}
      {pending, [{:send, _}]} = Lockdown.step(active, {:call, :c1, {:start_service, "bad"}})
      {queued, []} = Lockdown.step(pending, {:call, :c2, :query_type})

      for frame <- [
            %{},
            %{"Port" => "1"},
            %{"Port" => 1.0},
            %{"Port" => -1},
            %{"Port" => 0},
            %{"Port" => 65_536}
          ] do
        assert {next,
                [
                  {:reply, :c1, {:error, %Error{reason: :invalid_frame}}},
                  {:send, %{"Request" => "QueryType"}}
                ]} = Lockdown.step(queued, {:frame, frame})

        assert {^active, [{:reply, :c2, {:ok, "type"}}]} =
                 Lockdown.step(next, {:frame, %{"Type" => "type"}})
      end
    end

    test "StartService accepts both port limits and preserves the service SSL flag" do
      active = %Lockdown{phase: :session_active, session_id: "sid"}
      {pending, [{:send, _}]} = Lockdown.step(active, {:call, :c1, {:start_service, "svc"}})

      for port <- [1, 65_535], ssl? <- [false, true] do
        frame = %{"Port" => port, "EnableServiceSSL" => ssl?}

        assert {^active, [{:reply, :c1, {:ok, %{port: ^port, ssl?: ^ssl?}}}]} =
                 Lockdown.step(pending, {:frame, frame})
      end
    end

    test "full StartSession -> TLS upgrade -> queued StartService -> StopSession lifecycle" do
      m = Lockdown.new()
      pair = %{opaque: :pair_record}

      {m, [{:send, start_wire}]} =
        Lockdown.step(m, {:call, :c1, {:start_session, "host-1", "buid-1", pair}})

      assert start_wire["Request"] == "StartSession"
      assert m.phase == :starting_session

      # Concurrent StartService arrives while session is starting; must be queued, not sent.
      {m, []} = Lockdown.step(m, {:call, :c2, {:start_service, "com.apple.syslog_relay"}})
      assert length(m.queue) == 1

      # Device replies requiring SSL -> enters :upgrading_tls, emits {:upgrade_tls, pair}, no send!
      {m, [{:upgrade_tls, ^pair}]} =
        Lockdown.step(m, {:frame, %{"SessionID" => "sid-42", "EnableSessionSSL" => true}})

      assert m.phase == :upgrading_tls
      assert m.session_id == "sid-42"

      # Another call during :upgrading_tls is also queued with no cleartext send.
      {m, []} = Lockdown.step(m, {:call, :c3, :stop_session})

      # TLS upgrade succeeds -> replies :ok to :c1 and dispatches queued :c2 StartService.
      {m, [{:reply, :c1, :ok}, {:send, svc_wire}]} = Lockdown.step(m, :tls_upgraded)
      assert m.phase == :session_active
      assert m.ssl_enabled? == true
      assert svc_wire["Request"] == "StartService"
      assert svc_wire["Service"] == "com.apple.syslog_relay"

      # StartService response -> replies to :c2 and dispatches queued :c3 StopSession with exact sid.
      {m, [{:reply, :c2, {:ok, %{port: 49_999, ssl?: true}}}, {:send, stop_wire}]} =
        Lockdown.step(m, {:frame, %{"Port" => 49_999, "EnableServiceSSL" => true}})

      assert stop_wire["Request"] == "StopSession"
      assert stop_wire["SessionID"] == "sid-42"
      assert m.phase == :stopping

      {m, [{:reply, :c3, :ok}, :close]} = Lockdown.step(m, {:frame, %{}})
      assert m.phase == :closed
      assert m.session_id == nil
      assert m.pending == nil
      assert m.queue == []
    end

    test "a raw StartService queued across plaintext stop and restart uses the new session" do
      active = %Lockdown{phase: :session_active, session_id: "old"}
      {stopping, [{:send, _}]} = Lockdown.step(active, {:call, :owner, :stop_session})
      restart = {:start_session, "host", "buid", :record}
      {queued, []} = Lockdown.step(stopping, {:call, :restart, restart})
      {queued, []} = Lockdown.step(queued, {:call, :borrower, {:start_service, "svc"}})

      {starting, [{:reply, :owner, :ok}, {:send, %{"Request" => "StartSession"}}]} =
        Lockdown.step(queued, {:frame, %{}})

      {serving,
       [{:reply, :restart, :ok}, {:send, %{"Request" => "StartService", "Service" => "svc"}}]} =
        Lockdown.step(starting, {:frame, %{"SessionID" => "new", "EnableSessionSSL" => false}})

      assert serving.session_id == "new"
    end

    test "returns to :connected after plaintext StopSession and handles queued vs pending timeouts" do
      m = Lockdown.new()
      {m, [{:send, _}]} = Lockdown.step(m, {:call, :c1, {:start_session, "h", "b", :pr}})

      {m, [{:reply, :c1, :ok}]} =
        Lockdown.step(m, {:frame, %{"SessionID" => "sid-plain", "EnableSessionSSL" => false}})

      assert m.phase == :session_active
      assert m.ssl_enabled? == false

      {m, [{:send, _}]} = Lockdown.step(m, {:call, :c2, :stop_session})
      {m, [{:reply, :c2, :ok}]} = Lockdown.step(m, {:frame, %{}})
      assert m.phase == :connected
      assert m.session_id == nil

      # Queued timeout drops only the queued caller without closing the stream
      {m, [{:send, _}]} = Lockdown.step(m, {:call, :c3, :query_type})
      {m, []} = Lockdown.step(m, {:call, :c4, {:get_value, nil, "DeviceName"}})
      {m, []} = Lockdown.step(m, {:call, :c5, :query_type})

      {m, [{:reply, :c4, {:error, %Error{reason: :timeout}}}]} =
        Lockdown.step(m, {:timeout, :c4})

      assert m.phase == :connected
      assert m.pending == {:c3, :query_type}
      assert m.queue == [{:c5, :query_type}]

      # Pending timeout closes the stream and fails remaining queued callers with :closed
      {m,
       [
         {:reply, :c3, {:error, %Error{reason: :timeout}}},
         {:reply, :c5, {:error, %Error{reason: :closed}}},
         :close
       ]} = Lockdown.step(m, {:timeout, :c3})

      assert m.phase == :closed
      assert m.pending == nil
      assert m.queue == []
    end

    test "fails pending and all queued callers on tls_failed or closed" do
      {m, _} = Lockdown.step(Lockdown.new(), {:call, :c1, {:start_session, "h", "b", :pr}})
      {m, _} = Lockdown.step(m, {:call, :c2, {:start_service, "com.apple.afc"}})
      {m, _} = Lockdown.step(m, {:frame, %{"SessionID" => "sid-1", "EnableSessionSSL" => true}})

      {m, actions} = Lockdown.step(m, {:tls_failed, :handshake_failure})

      assert m.phase == :closed
      assert m.pending == nil
      assert m.queue == []

      assert actions == [
               {:reply, :c1, {:error, %Error{reason: :tls_failed, detail: :handshake_failure}}},
               {:reply, :c2, {:error, %Error{reason: :tls_failed, detail: :handshake_failure}}},
               :close
             ]
    end
  end

  describe "Syslog" do
    test "enforces :active integer credit, emits :passive, and applies backpressure" do
      {m, [:pull_socket]} = Syslog.init(Syslog.new(2))
      assert m.socket_armed? == true

      # Chunk delivers 4 entries while credit is 2 -> deliver 2, emit :passive, buffer 2, do NOT pull!
      {m, actions} = Syslog.step(m, {:data, <<"a", 0, "b", 0, "c", 0, "d", 0>>})

      assert actions == [{:deliver, "a"}, {:deliver, "b"}, :notify_passive]
      assert m.active == false
      assert m.socket_armed? == false
      assert m.queue == ["c", "d"]

      # Replenish with :once -> delivers "c" from queue, still does not arm socket.
      {:ok, m, actions} = Syslog.set_active(m, :once)
      assert actions == [{:deliver, "c"}]
      assert m.active == false
      assert m.socket_armed? == false
      assert m.queue == ["d"]

      # Replenish with 2 -> delivers "d", queue empty with 1 credit left -> arms socket!
      {:ok, m, actions} = Syslog.set_active(m, 2)
      assert actions == [{:deliver, "d"}, :pull_socket]
      assert m.active == 1
      assert m.socket_armed? == true
      assert m.queue == []
    end

    test "re-arms socket if chunk has no complete frames yet" do
      {m, [:pull_socket]} = Syslog.init(Syslog.new(:once))
      {m, [:pull_socket]} = Syslog.step(m, {:data, "partial"})
      assert m.socket_armed? == true

      {m, [{:deliver, "partial-done"}]} = Syslog.step(m, {:data, <<"-done", 0>>})
      assert m.active == false
      assert m.socket_armed? == false
    end

    test "adds positive integer credit to remaining integer credit and matches :inet.setopts/2 transitions" do
      # Remaining integer credit is preserved additively without re-arming an already-armed socket.
      {m, [:pull_socket]} = Syslog.init(Syslog.new(2))
      assert {:ok, m, []} = Syslog.set_active(m, 1)
      assert m.active == 3
      assert m.socket_armed? == true

      # Four entries arrive -> delivers all 3 credits, emits :passive, buffers 4th.
      {m, actions} = Syslog.step(m, {:data, <<"a", 0, "b", 0, "c", 0, "d", 0>>})
      assert actions == [{:deliver, "a"}, {:deliver, "b"}, {:deliver, "c"}, :notify_passive]
      assert m.active == false
      assert m.socket_armed? == false
      assert m.queue == ["d"]

      # From :once, setting integer credit sets to n (does not add 1, matching :inet.setopts/2).
      {m_once, [:pull_socket]} = Syslog.init(Syslog.new(:once))
      assert {:ok, m_once, []} = Syslog.set_active(m_once, 2)
      assert m_once.active == 2

      # From true, setting integer credit sets to n.
      {m_true, [:pull_socket]} = Syslog.init(Syslog.new(true))
      assert {:ok, m_true, []} = Syslog.set_active(m_true, 2)
      assert m_true.active == 2

      # Replacing integer credit with :once, false, true, or 0 works as documented.
      assert {:ok, m_rep_once, []} = Syslog.set_active(m_true, :once)
      assert m_rep_once.active == :once

      assert {:ok, m_rep_false, []} = Syslog.set_active(m_true, false)
      assert m_rep_false.active == false

      assert {:ok, m_rep_zero, [:notify_passive]} = Syslog.set_active(m_true, 0)
      assert m_rep_zero.active == false

      assert {:ok, m_rep_true, []} = Syslog.set_active(m_true, true)
      assert m_rep_true.active == true

      # Negative integers remain rejected.
      assert {:error, %Error{reason: :invalid_option, detail: {:active, -1}}} =
               Syslog.set_active(m_true, -1)
    end

    test "delivers valid prefix entries up to credit before closing on a trailing oversized entry" do
      err = Error.new(:invalid_frame, :frame_too_large)
      chunk = <<"ok1", 0, "ok2", 0, "12345", 0>>

      # active: true delivers all valid prefix entries before error + close
      {m_true, [:pull_socket]} = Syslog.init(Syslog.new(true, 4))
      {m_true_closed, actions_true} = Syslog.step(m_true, {:data, chunk})

      assert actions_true == [
               {:deliver, "ok1"},
               {:deliver, "ok2"},
               {:notify_error, err},
               :close
             ]

      assert m_true_closed.phase == :closed
      assert m_true_closed.socket_armed? == false
      assert m_true_closed.queue == []

      # active: :once delivers only 1 entry (respecting credit) before error + close
      {m_once, [:pull_socket]} = Syslog.init(Syslog.new(:once, 4))
      {m_once_closed, actions_once} = Syslog.step(m_once, {:data, chunk})

      assert actions_once == [{:deliver, "ok1"}, {:notify_error, err}, :close]
      assert m_once_closed.phase == :closed
      assert m_once_closed.active == false
      assert m_once_closed.socket_armed? == false
      assert m_once_closed.queue == []

      # active: 1 delivers 1 entry and emits :notify_passive before error + close
      {m_one, [:pull_socket]} = Syslog.init(Syslog.new(1, 4))
      {m_one_closed, actions_one} = Syslog.step(m_one, {:data, chunk})

      assert actions_one == [{:deliver, "ok1"}, :notify_passive, {:notify_error, err}, :close]
      assert m_one_closed.phase == :closed
      assert m_one_closed.active == false
      assert m_one_closed.queue == []

      # active: false delivers 0 entries before error + close
      {m_passive, []} = Syslog.init(Syslog.new(false, 4))
      {m_passive_closed, actions_passive} = Syslog.step(m_passive, {:data, chunk})

      assert actions_passive == [{:notify_error, err}, :close]
      assert m_passive_closed.phase == :closed
      assert m_passive_closed.active == false
      assert m_passive_closed.queue == []
    end
  end
end
