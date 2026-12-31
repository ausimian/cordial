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
    test "rejects privileged requests when unauthenticated without sending" do
      m = Lockdown.new()

      for request <- [{:start_service, "com.apple.afc"}, :stop_session] do
        assert {^m, [{:reply, {:error, %Error{reason: :not_authenticated}}}]} =
                 Lockdown.step(m, {:request, request})
      end
    end

    test "inspection and pairing requests are sent before and after authentication" do
      for phase <- [:connected, :session_active],
          {request, wire} <- [
            {:query_type, "QueryType"},
            {{:get_value, nil, "ProductVersion"}, "GetValue"},
            {{:pair, %{"HostID" => "h"}}, "Pair"},
            {{:validate_pair, %{"HostID" => "h"}}, "ValidatePair"},
            {{:unpair, %{"HostID" => "h"}}, "Unpair"}
          ] do
        m = %Lockdown{phase: phase, session_id: "sid"}

        assert {%Lockdown{phase: ^phase, pending: ^request}, [{:send, %{"Request" => ^wire}}]} =
                 Lockdown.step(m, {:request, request})
      end
    end

    test "a second request while one is in flight is rejected without sending" do
      active = %Lockdown{phase: :session_active, session_id: "sid"}
      {pending, [{:send, _}]} = Lockdown.step(active, {:request, :query_type})

      assert {^pending, [{:reply, {:error, %Error{reason: :invalid_state, detail: :busy}}}]} =
               Lockdown.step(pending, {:request, {:start_service, "svc"}})
    end

    test "StartService rejects malformed ports and stays usable" do
      active = %Lockdown{phase: :session_active, session_id: "sid"}
      {pending, [{:send, _}]} = Lockdown.step(active, {:request, {:start_service, "bad"}})

      for frame <- [
            %{},
            %{"Port" => "1"},
            %{"Port" => 1.0},
            %{"Port" => -1},
            %{"Port" => 0},
            %{"Port" => 65_536}
          ] do
        assert {^active,
                [
                  {:reply,
                   {:error, %Error{reason: :invalid_frame, detail: :unexpected_lockdown_response}}}
                ]} = Lockdown.step(pending, {:frame, frame})
      end
    end

    test "StartService accepts both port limits and preserves the service SSL flag" do
      active = %Lockdown{phase: :session_active, session_id: "sid"}
      {pending, [{:send, _}]} = Lockdown.step(active, {:request, {:start_service, "svc"}})

      for port <- [1, 65_535], ssl? <- [false, true] do
        frame = %{"Port" => port, "EnableServiceSSL" => ssl?}

        assert {^active, [{:reply, {:ok, %{port: ^port, ssl?: ^ssl?}}}]} =
                 Lockdown.step(pending, {:frame, frame})
      end
    end

    test "full StartSession -> TLS upgrade -> StartService -> StopSession lifecycle" do
      m = Lockdown.new()
      pair = %{opaque: :pair_record}

      {m, [{:send, start_wire}]} =
        Lockdown.step(m, {:request, {:start_session, "host-1", "buid-1", pair}})

      assert %{"Request" => "StartSession", "HostID" => "host-1", "SystemBUID" => "buid-1"} =
               start_wire

      assert m.phase == :starting_session

      # The device asks for SSL: nothing is sent or answered until the handshake ends.
      {m, [{:upgrade_tls, ^pair}]} =
        Lockdown.step(m, {:frame, %{"SessionID" => "sid-42", "EnableSessionSSL" => true}})

      assert m.phase == :upgrading_tls
      assert m.session_id == "sid-42"

      assert {^m, [{:reply, {:error, %Error{reason: :invalid_state, detail: :busy}}}]} =
               Lockdown.step(m, {:request, :stop_session})

      {m, [{:reply, :ok}]} = Lockdown.step(m, :tls_upgraded)
      assert %Lockdown{phase: :session_active, ssl_enabled?: true, pending: nil} = m

      {m, [{:send, svc_wire}]} =
        Lockdown.step(m, {:request, {:start_service, "com.apple.syslog_relay"}})

      assert %{"Request" => "StartService", "Service" => "com.apple.syslog_relay"} = svc_wire

      {m, [{:reply, {:ok, %{port: 49_999, ssl?: true}}}]} =
        Lockdown.step(m, {:frame, %{"Port" => 49_999, "EnableServiceSSL" => true}})

      {m, [{:send, stop_wire}]} = Lockdown.step(m, {:request, :stop_session})
      assert %{"Request" => "StopSession", "SessionID" => "sid-42"} = stop_wire
      assert m.phase == :stopping

      {m, [{:reply, :ok}, :close]} = Lockdown.step(m, {:frame, %{}})
      assert %Lockdown{phase: :closed, session_id: nil, pending: nil, ssl_enabled?: false} = m

      assert {^m, [{:reply, {:error, %Error{reason: :closed}}}]} =
               Lockdown.step(m, {:request, :query_type})
    end

    test "a plaintext session becomes active without a TLS upgrade" do
      {starting, [{:send, _}]} =
        Lockdown.step(Lockdown.new(), {:request, {:start_session, "h", "b", :record}})

      assert {%Lockdown{phase: :session_active, session_id: "sid", ssl_enabled?: false},
              [{:reply, :ok}]} =
               Lockdown.step(starting, {:frame, %{"SessionID" => "sid"}})
    end

    test "a rejected StartSession returns to :connected so the caller can pair and retry" do
      fresh = Lockdown.new()
      start = {:request, {:start_session, "h", "b", :record}}
      {starting, [{:send, _}]} = Lockdown.step(fresh, start)

      for {frame, reason} <- [
            {%{"Error" => "InvalidHostID"}, :lockdown_error},
            {%{"Unexpected" => true}, :invalid_frame}
          ] do
        assert {^fresh, [{:reply, {:error, %Error{reason: ^reason}}}]} =
                 Lockdown.step(starting, {:frame, frame})
      end

      {pairing, [{:send, %{"Request" => "Pair"}}]} =
        Lockdown.step(fresh, {:request, {:pair, %{"HostID" => "h"}}})

      {^fresh, [{:reply, {:ok, %{"Paired" => true}}}]} =
        Lockdown.step(pairing, {:frame, %{"Paired" => true}})

      assert {^starting, [{:send, %{"Request" => "StartSession"}}]} = Lockdown.step(fresh, start)
    end

    test "a device error leaves the connection usable" do
      active = %Lockdown{phase: :session_active, session_id: "sid"}
      {pending, [{:send, _}]} = Lockdown.step(active, {:request, {:start_service, "nope"}})

      assert {^active,
              [{:reply, {:error, %Error{reason: :lockdown_error, detail: "InvalidService"}}}]} =
               Lockdown.step(pending, {:frame, %{"Error" => "InvalidService"}})
    end

    test "StopSession closes whatever the device replies" do
      active = %Lockdown{phase: :session_active, session_id: "sid", ssl_enabled?: true}
      {stopping, [{:send, _}]} = Lockdown.step(active, {:request, :stop_session})

      assert {%Lockdown{phase: :closed}, [{:reply, :ok}, :close]} =
               Lockdown.step(stopping, {:frame, %{}})

      assert {%Lockdown{phase: :closed},
              [{:reply, {:error, %Error{reason: :lockdown_error, detail: "Nope"}}}, :close]} =
               Lockdown.step(stopping, {:frame, %{"Error" => "Nope"}})
    end

    test "timeouts, transport failures and malformed frames fail the request and close" do
      active = %Lockdown{phase: :session_active, session_id: "sid"}
      {pending, [{:send, _}]} = Lockdown.step(active, {:request, :query_type})

      for {event, reason} <- [
            {:timeout, :timeout},
            {:closed, :closed},
            {{:error, :econnreset}, :transport_error},
            {{:error, Error.new(:invalid_frame, :incomplete_frame)}, :invalid_frame},
            {{:frame, "not a map"}, :invalid_frame}
          ] do
        assert {%Lockdown{phase: :closed, pending: nil, session_id: nil} = closed,
                [{:reply, {:error, %Error{reason: ^reason}}}, :close]} =
                 Lockdown.step(pending, event)

        assert {^closed, []} = Lockdown.step(closed, event)
      end

      # Nothing is in flight: a timeout is not an event for an idle connection.
      assert {^active, []} = Lockdown.step(active, :timeout)
      assert {%Lockdown{phase: :closed}, [:close]} = Lockdown.step(active, :closed)
    end

    test "a failed or interrupted TLS upgrade fails StartSession and closes" do
      {starting, _} =
        Lockdown.step(Lockdown.new(), {:request, {:start_session, "h", "b", :record}})

      {upgrading, [{:upgrade_tls, :record}]} =
        Lockdown.step(starting, {:frame, %{"SessionID" => "sid", "EnableSessionSSL" => true}})

      for {event, reason, detail} <- [
            {{:tls_failed, :handshake_failure}, :tls_failed, :handshake_failure},
            {{:frame, %{}}, :invalid_frame, :frame_during_tls_upgrade},
            {:timeout, :timeout, nil},
            {:closed, :closed, nil}
          ] do
        assert {%Lockdown{phase: :closed},
                [{:reply, {:error, %Error{reason: ^reason, detail: ^detail}}}, :close]} =
                 Lockdown.step(upgrading, event)
      end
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

    test "delivers all valid prefix entries across credit batches before emitting a deferred framing error" do
      err = Error.new(:invalid_frame, :frame_too_large)
      chunk = <<"ok1", 0, "ok2", 0, "12345", 0>>

      # active: true drains all valid prefix entries immediately before error + close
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

      # active: :once delivers 1 entry and closes socket immediately, deferring error until "ok2" drains
      {m_once, [:pull_socket]} = Syslog.init(Syslog.new(:once, 4))
      {m_once_draining, actions_once} = Syslog.step(m_once, {:data, chunk})

      assert actions_once == [{:deliver, "ok1"}, :close]
      assert m_once_draining.phase == {:draining, err}
      assert m_once_draining.active == false
      assert m_once_draining.socket_armed? == false
      assert m_once_draining.queue == ["ok2"]

      # While draining: init/1 and further transport events are no-ops; passive set_active preserves queue
      assert {^m_once_draining, []} = Syslog.init(m_once_draining)
      assert {^m_once_draining, []} = Syslog.step(m_once_draining, :closed)
      assert {^m_once_draining, []} = Syslog.step(m_once_draining, {:error, :econnreset})
      assert {^m_once_draining, []} = Syslog.step(m_once_draining, {:data, <<"ignored", 0>>})
      assert {:ok, ^m_once_draining, []} = Syslog.set_active(m_once_draining, false)
      assert {:ok, ^m_once_draining, [:notify_passive]} = Syslog.set_active(m_once_draining, 0)

      assert {:error, %Error{reason: :invalid_option, detail: {:active, -1}}} =
               Syslog.set_active(m_once_draining, -1)

      # Next :once credit drains "ok2", emits deferred error (without re-arming or closing twice), and closes
      {:ok, m_once_closed, actions_once2} = Syslog.set_active(m_once_draining, :once)
      assert actions_once2 == [{:deliver, "ok2"}, {:notify_error, err}]
      assert m_once_closed.phase == :closed
      assert m_once_closed.active == false
      assert m_once_closed.socket_armed? == false
      assert m_once_closed.queue == []
      assert {:error, %Error{reason: :closed}} = Syslog.set_active(m_once_closed, :once)

      # active: 1 with 3 valid prefix entries drains 1 per grant with :notify_passive before final error
      chunk3 = <<"ok1", 0, "ok2", 0, "ok3", 0, "12345", 0>>
      {m_one, [:pull_socket]} = Syslog.init(Syslog.new(1, 4))
      {m_one_d1, actions_one1} = Syslog.step(m_one, {:data, chunk3})

      assert actions_one1 == [{:deliver, "ok1"}, :notify_passive, :close]
      assert m_one_d1.phase == {:draining, err}
      assert m_one_d1.active == false
      assert m_one_d1.socket_armed? == false
      assert m_one_d1.queue == ["ok2", "ok3"]

      {:ok, m_one_d2, actions_one2} = Syslog.set_active(m_one_d1, 1)
      assert actions_one2 == [{:deliver, "ok2"}, :notify_passive]
      assert m_one_d2.phase == {:draining, err}
      assert m_one_d2.queue == ["ok3"]

      {:ok, m_one_closed, actions_one3} = Syslog.set_active(m_one_d2, 1)
      assert actions_one3 == [{:deliver, "ok3"}, :notify_passive, {:notify_error, err}]
      assert m_one_closed.phase == :closed
      assert m_one_closed.active == false
      assert m_one_closed.queue == []

      # Granting more credit than remaining queued entries emits deferred error without :notify_passive
      {:ok, m_over_closed, actions_over} = Syslog.set_active(m_one_d1, 5)
      assert actions_over == [{:deliver, "ok2"}, {:deliver, "ok3"}, {:notify_error, err}]
      assert m_over_closed.phase == :closed
      assert m_over_closed.active == 3
      assert m_over_closed.socket_armed? == false
      assert m_over_closed.queue == []

      # active: false with valid prefix entries closes socket, retains all entries, and drains on active: true
      {m_passive, []} = Syslog.init(Syslog.new(false, 4))
      {m_passive_draining, actions_passive1} = Syslog.step(m_passive, {:data, chunk})

      assert actions_passive1 == [:close]
      assert m_passive_draining.phase == {:draining, err}
      assert m_passive_draining.active == false
      assert m_passive_draining.socket_armed? == false
      assert m_passive_draining.queue == ["ok1", "ok2"]

      {:ok, m_passive_closed, actions_passive2} = Syslog.set_active(m_passive_draining, true)
      assert actions_passive2 == [{:deliver, "ok1"}, {:deliver, "ok2"}, {:notify_error, err}]
      assert m_passive_closed.phase == :closed
      assert m_passive_closed.active == true
      assert m_passive_closed.queue == []

      # active: false with zero valid prefix entries emits error + close immediately
      {m_empty_closed, actions_empty} = Syslog.step(m_passive, {:data, <<"12345", 0>>})
      assert actions_empty == [{:notify_error, err}, :close]
      assert m_empty_closed.phase == :closed
      assert m_empty_closed.queue == []

      # Exact credit match (1 valid entry + oversized under active: :once / active: 1) closes immediately
      single_chunk = <<"ok1", 0, "12345", 0>>
      {m_once_exact, actions_once_exact} = Syslog.step(m_once, {:data, single_chunk})
      assert actions_once_exact == [{:deliver, "ok1"}, {:notify_error, err}, :close]
      assert m_once_exact.phase == :closed

      {m_one_exact, actions_one_exact} = Syslog.step(m_one, {:data, single_chunk})

      assert actions_one_exact == [
               {:deliver, "ok1"},
               :notify_passive,
               {:notify_error, err},
               :close
             ]

      assert m_one_exact.phase == :closed
    end
  end
end
