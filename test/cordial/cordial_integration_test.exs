defmodule Cordial.IntegrationTest do
  use ExUnit.Case, async: true

  import ExUnit.CaptureLog

  alias Cordial.{Channel, Device, Error, Lockdown, Usbmux}
  alias Cordial.Test.{FakeTransport, MockUsbmuxd, Sync}
  alias Cordial.Wire.{LengthFrame, MuxFrame}

  # Delegates to `FakeTransport`, reporting each budgeted callback's timeout to
  # the calling process as `{:transport_budget, callback, timeout}`.
  defmodule BudgetTransport do
    @behaviour Cordial.Transport

    alias Cordial.Test.FakeTransport

    @impl true
    def connect(endpoint, timeout) do
      report(:connect, timeout)
      FakeTransport.connect(endpoint, timeout)
    end

    @impl true
    def send(sock, payload, timeout) do
      report(:send, timeout)
      FakeTransport.send(sock, payload, timeout)
    end

    @impl true
    def upgrade_tls(sock, creds, timeout) do
      report(:upgrade_tls, timeout)
      FakeTransport.upgrade_tls(sock, creds, timeout)
    end

    @impl true
    defdelegate recv(sock, len, timeout), to: FakeTransport
    @impl true
    defdelegate setopts(sock, opts), to: FakeTransport
    @impl true
    defdelegate controlling_process(sock, pid), to: FakeTransport
    @impl true
    defdelegate close(sock), to: FakeTransport
    @impl true
    defdelegate handle_msg(msg, sock), to: FakeTransport

    defp report(callback, timeout),
      do: Kernel.send(self(), {:transport_budget, callback, timeout})
  end

  setup_all do
    {:ok, tls: MockUsbmuxd.tls_materials()}
  end

  defp start_mock(opts) do
    {:ok, mock} = MockUsbmuxd.start_link(opts)
    on_exit(fn -> MockUsbmuxd.stop(mock) end)
    {mock, MockUsbmuxd.endpoint(mock)}
  end

  defp plist_echo_handler(mode, sock) do
    recv_exact = fn
      0 -> {:ok, <<>>}
      n -> if(mode == :ssl, do: :ssl.recv(sock, n, 5_000), else: :gen_tcp.recv(sock, n, 5_000))
    end

    send_fn = fn data ->
      if(mode == :ssl, do: :ssl.send(sock, data), else: :gen_tcp.send(sock, data))
    end

    with {:ok, <<len::unsigned-big-32>>} <- recv_exact.(4),
         {:ok, body} <- recv_exact.(len),
         {:ok, req} <- LengthFrame.decode_raw_plist(body),
         {:ok, resp} <-
           LengthFrame.encode_plist(%{"Echo" => req, "Transport" => Atom.to_string(mode)}) do
      send_fn.(resp)
    end
  end

  describe "stateless usbmuxd discovery and metadata" do
    test "devices/1, device/2 (preferring USB over Network), read_buid/1, and read_pair_record/2",
         %{tls: tls} do
      devices = [
        %{id: 1, udid: "UDID-DUAL", connection_type: "Network", product_id: 4776},
        %{id: 2, udid: "UDID-DUAL", connection_type: "USB", product_id: 4776, location_id: 100},
        %{id: 3, udid: "UDID-ONLY-NET", connection_type: "Network", product_id: 4777}
      ]

      {_mock, ep} =
        start_mock(
          buid: "HOST-BUID-XYZ",
          devices: devices,
          pair_records: %{"UDID-DUAL" => tls.pair_record_map}
        )

      assert {:ok, listed} = Cordial.devices(endpoint: ep)
      assert length(listed) == 3
      assert Enum.map(listed, & &1.id) == [1, 2, 3]

      # Prefers USB when both USB and Network exist for the same UDID
      assert {:ok, %Device{id: 2, udid: "UDID-DUAL", connection_type: :usb}} =
               Cordial.device("UDID-DUAL", endpoint: ep)

      assert {:ok, %Device{id: 3, udid: "UDID-ONLY-NET", connection_type: :network}} =
               Cordial.device("UDID-ONLY-NET", endpoint: ep)

      assert {:error, %Error{reason: :device_not_found, detail: "MISSING"}} =
               Cordial.device("MISSING", endpoint: ep)

      assert {:ok, "HOST-BUID-XYZ"} = Cordial.read_buid(endpoint: ep)

      assert {:ok, %{"HostID" => "MOCK-HOST-ID-1234", "SystemBUID" => "MOCK-SYSTEM-BUID-5678"}} =
               Cordial.read_pair_record("UDID-DUAL", endpoint: ep)

      assert {:error, %Error{reason: :pair_record_not_found, detail: "MISSING"}} =
               Cordial.read_pair_record("MISSING", endpoint: ep)
    end

    test "rejects a request that cannot be encoded without opening a usbmuxd connection" do
      endpoint = start_supervised!({FakeTransport, notify: self()}, id: make_ref())

      assert {:error, %Error{reason: :invalid_frame, detail: {:plist_encode, _}}} =
               Cordial.read_pair_record(<<"UDID", 0>>,
                 transport: FakeTransport,
                 endpoint: endpoint
               )

      refute_received {:fake_transport_connected, _}
    end
  end

  defmodule AlternateTransport do
    alias Cordial.Transport.Socket

    def connect(fun, timeout) when is_function(fun, 1), do: fun.(timeout)
    defdelegate connect(endpoint, timeout), to: Socket
    defdelegate send(socket, data, timeout), to: Socket
    defdelegate recv(socket, length, timeout), to: Socket
    defdelegate close(socket), to: Socket
    defdelegate setopts(socket, opts), to: Socket
    defdelegate controlling_process(socket, pid), to: Socket
    defdelegate handle_msg(msg, socket), to: Socket
    def upgrade_tls(_socket, %{"Test" => "raise"}, _timeout), do: raise("TLS setup failed")
    defdelegate upgrade_tls(socket, credentials, timeout), to: Socket
  end

  describe "device origin" do
    test "colliding IDs stay on the discovering daemon without another lookup", %{tls: tls} do
      {a, endpoint_a} =
        start_mock(
          devices: [%{id: 7, udid: "aa"}],
          port_handlers: %{{7, 8100} => {:with_banner, "aa", fn _ -> :ok end}},
          pair_records: %{"aa" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts
        )

      {b, endpoint_b} =
        start_mock(
          devices: [%{id: 7, udid: "bb"}],
          port_handlers: %{{7, 8100} => {:with_banner, "bb", fn _ -> :ok end}}
        )

      opts = [endpoint: endpoint_a, transport: AlternateTransport]
      assert {:ok, [device]} = Cordial.devices(opts)
      assert {:ok, ^device} = Cordial.device("aa", opts)
      MockUsbmuxd.clear_events(a)

      for overrides <- [[], opts] do
        assert {:ok, %Channel{transport: AlternateTransport} = ch} =
                 Cordial.connect(device, 8100, overrides)

        assert {:ok, "aa"} = Channel.recv(ch, 2, 5_000)
        assert :ok = Channel.close(ch)
      end

      assert {:ok, "Mock iPhone"} =
               Cordial.with_session(device, fn conn ->
                 assert {:ok, %{transport: AlternateTransport, endpoint: ^endpoint_a}} =
                          Lockdown.context(conn)

                 Lockdown.get_value(conn, key: "DeviceName")
               end)

      events = MockUsbmuxd.events(a)
      assert {:read_pair_record, "aa"} in events
      refute :list_devices in events
      MockUsbmuxd.clear_events(a)

      for overrides <- [
            [endpoint: endpoint_b],
            [transport: Cordial.IntegrationTest.NoConnectTransport]
          ] do
        assert_raise ArgumentError, fn -> Cordial.connect(device, 8100, overrides) end
        assert_raise ArgumentError, fn -> Lockdown.open(device, overrides) end
        assert_raise ArgumentError, fn -> Cordial.open_service(device, "test", overrides) end
      end

      refute_received {:unexpected_connect, _}
      assert MockUsbmuxd.events(a) == []
      assert MockUsbmuxd.events(b) == []
    end
  end

  describe "connect/3 raw TCP port forwarding" do
    test "forwards raw bytes by UDID and %Device{}, preserving back-to-back tunnel banner bytes" do
      dev_cfg = %{id: 5, udid: "UDID-TUN-5", connection_type: "USB"}
      dev_struct = %Device{id: 5, udid: "UDID-TUN-5", connection_type: :usb}

      {mock, ep} =
        start_mock(
          devices: [dev_cfg],
          port_handlers: %{
            {5, 8100} =>
              {:with_banner, "SSH-2.0-Mock\r\n",
               fn sock ->
                 case :gen_tcp.recv(sock, 12, 5_000) do
                   {:ok, "CLIENT-HELLO"} -> :ok = :gen_tcp.send(sock, "SERVER-ACK")
                   {:error, :closed} -> :ok
                 end
               end}
          }
        )

      # By UDID
      assert {:ok, %Channel{ssl?: false} = ch1} =
               Cordial.connect("UDID-TUN-5", 8100, endpoint: ep)

      assert {:ok, "SSH-2.0-Mock\r\n"} = Channel.recv(ch1, 14, 5_000)
      assert :ok == Channel.send(ch1, "CLIENT-HELLO")
      assert {:ok, "SERVER-ACK"} = Channel.recv(ch1, 10, 5_000)
      assert :ok == Channel.close(ch1)

      # By %Device{} avoids ListDevices
      MockUsbmuxd.clear_events(mock)
      assert {:ok, %Channel{ssl?: false} = ch2} = Cordial.connect(dev_struct, 8100, endpoint: ep)
      assert {:ok, "SSH-2.0-Mock\r\n"} = Channel.recv(ch2, 14, 5_000)
      assert :ok == Channel.close(ch2)

      events = MockUsbmuxd.events(mock)
      refute :list_devices in events
      assert {:connect, 5, 8100} in events

      # Refused port returns :usbmux_error :connection_refused
      assert {:error, %Error{reason: :usbmux_error, detail: :connection_refused}} =
               Cordial.connect(dev_struct, 9999, endpoint: ep)

      # Invalid port
      assert_raise FunctionClauseError, fn ->
        Cordial.connect(dev_struct, 70_000, endpoint: ep)
      end
    end

    test "sends one tagged Connect request and closes the socket unless the reply is Result 0" do
      dev = %Device{id: 7, udid: "UDID-FAKE-7", connection_type: :usb}
      ok_reply = %{"MessageType" => "Result", "Number" => 0}

      {id, {1, request}, result} = connect_via_fake_peer(dev, 8100, 1, ok_reply)

      assert request == %{
               "MessageType" => "Connect",
               "DeviceID" => 7,
               "PortNumber" => MuxFrame.swap16(8100),
               "ProgName" => "cordial",
               "ClientVersionString" => "cordial"
             }

      assert {:ok, %Channel{transport: FakeTransport, ssl?: false} = ch} = result
      refute_received {:fake_transport_closed, ^id}
      assert :ok == Channel.close(ch)
      assert_received {:fake_transport_closed, ^id}

      rejections = [
        {1, %{"MessageType" => "Result", "Number" => 3},
         %Error{reason: :usbmux_error, detail: :connection_refused}},
        {1, %{"MessageType" => "Result", "Number" => "0"},
         %Error{reason: :invalid_frame, detail: :unexpected_connect_response}},
        {1, %{"Number" => 0},
         %Error{reason: :invalid_frame, detail: :unexpected_connect_response}},
        {2, ok_reply, %Error{reason: :invalid_frame, detail: :unexpected_mux_tag}}
      ]

      for {reply_tag, reply, expected} <- rejections do
        {id, _request, result} = connect_via_fake_peer(dev, 8100, reply_tag, reply)
        assert {:error, ^expected} = result
        assert_received {:fake_transport_closed, ^id}
      end
    end

    test "passes the remaining deadline to a custom transport's connect, send, and upgrade_tls" do
      dev = %Device{id: 7, udid: "UDID-FAKE-7", connection_type: :usb}
      ok_reply = %{"MessageType" => "Result", "Number" => 0}

      {_id, _request, result} =
        connect_via_fake_peer(dev, 8100, 1, ok_reply, BudgetTransport)

      assert {:ok, %Channel{transport: BudgetTransport} = ch} = result
      assert_received {:transport_budget, :connect, connect_budget}
      assert_received {:transport_budget, :send, send_budget}
      assert connect_budget in 1..5_000
      assert send_budget in 1..connect_budget

      # The peer has detached, so these calls fail; what matters is the budget
      # each one hands the transport.
      assert {:error, %Error{}} = Channel.request_plist(ch, %{"Request" => "Ping"}, 750)
      assert_received {:transport_budget, :send, request_budget}
      assert request_budget in 1..750

      assert {:error, %Error{}} = Usbmux.upgrade_tls(ch, :creds, 1_234)
      assert_received {:transport_budget, :upgrade_tls, 1_234}
    end
  end

  # Runs `Cordial.connect/3` over a fresh `FakeTransport` endpoint whose peer
  # answers the `usbmuxd` request with `reply` on `reply_tag`. Returns the
  # connection id, the `{tag, payload}` the peer received, and the result.
  defp connect_via_fake_peer(device, port, reply_tag, reply, transport \\ FakeTransport) do
    endpoint = start_supervised!({FakeTransport, notify: self()}, id: make_ref())

    peer =
      Task.async(fn ->
        :ok = FakeTransport.attach_peer(endpoint)
        {:ok, frame} = FakeTransport.peer_recv(endpoint, 5_000)
        {:ok, %{tag: tag, payload: request}} = MuxFrame.decode_plist(frame)
        {:ok, encoded} = MuxFrame.encode_plist(reply_tag, reply)
        :ok = FakeTransport.peer_send(endpoint, encoded)

        # Stay attached until the caller has read the reply: a peer exit closes
        # the connection.
        receive do
          :release -> {tag, request}
        end
      end)

    result =
      Cordial.connect(device, port, transport: transport, endpoint: endpoint, timeout: 5_000)

    assert_received {:fake_transport_connected, id}
    send(peer.pid, :release)
    {id, Task.await(peer, 5_000), result}
  end

  # A device target needs one connection for Lockdown. A second connection
  # would be an automatic ReadPairRecord in the calling process.
  defp single_connection_opts(endpoint, supervisor) do
    caller = self()

    connect = fn timeout ->
      if self() == caller do
        raise "unexpected pair record lookup"
      end

      {:ok, sock} = AlternateTransport.connect(endpoint, timeout)
      send(caller, {:lockdown_socket, sock.socket})
      {:ok, sock}
    end

    [transport: AlternateTransport, endpoint: connect, supervisor: supervisor]
  end

  defmodule RebindingName do
    # Every lookup after the first returns the replacement.
    def whereis_name({original, replacement}) do
      Process.put({__MODULE__, original}, replacement) || original
    end
  end

  describe "with_session/3" do
    test "rejects unusable serial numbers without looking up a pair record or leaking the tunnel" do
      {mock, endpoint} = start_mock(devices: [%{id: 7, udid: "aa"}])
      supervisor = start_supervised!({DynamicSupervisor, strategy: :one_for_one})
      opts = single_connection_opts(endpoint, supervisor)

      for serial <- [nil, 42, "", "  ", <<255>>, "bad\0id"] do
        props = if is_nil(serial), do: %{}, else: %{"SerialNumber" => serial}
        device = Device.from_properties(7, props)

        assert {:error, %Error{reason: :invalid_udid}} =
                 Cordial.with_session(device, opts, fn _ -> flunk("unexpected callback") end)

        Sync.assert_no_children(supervisor)
        assert_received {:lockdown_socket, socket}
        assert {:error, _} = :inet.sockname(socket)
        assert MockUsbmuxd.events(mock) == [{:connect, 7, 62_078}]
        MockUsbmuxd.clear_events(mock)
      end
    end

    test "releases the owned connection when the caller rescues a setup exception" do
      {mock, endpoint} = start_mock(devices: [%{id: 7, udid: "aa"}])
      supervisor = start_supervised!({DynamicSupervisor, strategy: :one_for_one})
      opts = single_connection_opts(endpoint, supervisor)

      assert_raise RuntimeError, "unexpected pair record lookup", fn ->
        Cordial.with_session(%Device{id: 7, udid: "aa"}, opts, fn _ ->
          flunk("unexpected callback")
        end)
      end

      Sync.assert_no_children(supervisor)
      assert_received {:lockdown_socket, socket}
      assert {:error, _} = :inet.sockname(socket)
      assert MockUsbmuxd.events(mock) == [{:connect, 7, 62_078}]
    end

    test "an ID alone supports raw tunnels and sessions with explicit credentials", %{tls: tls} do
      {mock, endpoint} =
        start_mock(
          devices: [%{id: 7, udid: "aa"}],
          server_ssl_opts: tls.server_ssl_opts
        )

      device = Device.from_properties(7, %{})
      assert {:ok, channel} = Cordial.connect(device, 62_078, endpoint: endpoint)
      assert :ok = Channel.close(channel)
      opts = [endpoint: endpoint, pair_record: tls.pair_record]

      assert {:ok, :session_active} =
               Cordial.with_session(device, opts, fn conn ->
                 assert_raise RuntimeError, "borrowed", fn ->
                   Cordial.with_session(conn, fn _ -> raise "borrowed" end)
                 end

                 Lockdown.phase(conn)
               end)

      events = MockUsbmuxd.events(mock)
      refute Enum.any?(events, &match?({:read_pair_record, _}, &1))
      assert {:stop_session, "MOCK-SESSION-001"} in events
    end

    test "uses the first endpoint and transport consistently during setup", %{tls: tls} do
      {mock, endpoint} =
        start_mock(
          devices: [%{id: 7, udid: "aa"}],
          pair_records: %{"aa" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts
        )

      opts =
        [endpoint: endpoint, transport: AlternateTransport] ++
          [endpoint: :unused, transport: FakeTransport]

      assert {:ok, :session_active} = Cordial.with_session("aa", opts, &Lockdown.phase/1)
      assert {:read_pair_record, "aa"} in MockUsbmuxd.events(mock)
    end

    test "opens ephemeral TLS session for UDID and %Device{}, guarantees StopSession + teardown on return and exception",
         %{tls: tls} do
      dev_cfg = %{id: 20, udid: "UDID-SESS-20", connection_type: "USB"}
      dev_struct = %Device{id: 20, udid: "UDID-SESS-20", connection_type: :usb}

      {mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SESS-20" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts
        )

      custom_sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})

      # Normal return with UDID
      result =
        Cordial.with_session("UDID-SESS-20", [endpoint: ep, supervisor: custom_sup], fn conn ->
          assert {:ok, "Mock iPhone"} = Lockdown.get_value(conn, key: "DeviceName")
          {:custom_result, 42}
        end)

      assert result == {:custom_result, 42}
      Sync.assert_no_children(custom_sup)
      assert {:stop_session, "MOCK-SESSION-001"} in MockUsbmuxd.events(mock)

      # Exception inside callback still sends StopSession and cleans up worker
      MockUsbmuxd.clear_events(mock)

      assert_raise RuntimeError, "boom", fn ->
        Cordial.with_session(dev_struct, [endpoint: ep, supervisor: custom_sup], fn conn ->
          assert {:ok, "Mock iPhone"} = Lockdown.get_value(conn, key: "DeviceName")
          raise "boom"
        end)
      end

      Sync.assert_no_children(custom_sup)
      events = MockUsbmuxd.events(mock)
      refute :list_devices in events
      assert {:stop_session, "MOCK-SESSION-001"} in events
    end

    test "cleans up Lockdown worker if start_session fails", %{tls: tls} do
      dev_cfg = %{id: 21, udid: "UDID-FAIL-21", connection_type: "USB"}

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-FAIL-21" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{start_session_error: "InvalidHostID"}
        )

      custom_sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})

      assert {:error, %Error{reason: :lockdown_error, detail: "InvalidHostID"}} =
               Cordial.with_session(
                 "UDID-FAIL-21",
                 [endpoint: ep, supervisor: custom_sup],
                 fn _conn -> flunk("callback should not run") end
               )

      Sync.assert_no_children(custom_sup)
    end

    test "closes ephemeral session worker if caller is brutally killed", %{tls: tls} do
      dev_cfg = %{id: 23, udid: "UDID-KILL-23", connection_type: "USB"}

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-KILL-23" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts
        )

      custom_sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})
      parent = self()

      task =
        Task.async(fn ->
          Cordial.with_session("UDID-KILL-23", [endpoint: ep, supervisor: custom_sup], fn conn ->
            send(parent, {:entered, conn})
            Process.sleep(:infinity)
          end)
        end)

      assert_receive {:entered, conn}, 5_000
      mon = Process.monitor(conn)

      assert nil == Task.shutdown(task, :brutal_kill)
      assert_receive {:DOWN, ^mon, :process, ^conn, :normal}, 5_000
      Sync.assert_no_children(custom_sup)
    end

    test "reuses an already-open Cordial.Lockdown session (pid and registered name) without closing it",
         %{tls: tls} do
      dev_cfg = %{id: 22, udid: "UDID-REUSE-22", connection_type: "USB"}

      {mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-REUSE-22" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts
        )

      name = :"cordial_reuse_#{System.unique_integer([:positive])}"
      {:ok, conn} = Lockdown.open("UDID-REUSE-22", endpoint: ep, name: name)
      on_exit(fn -> Lockdown.stop(conn) end)
      assert :ok == Lockdown.start_session(conn)

      # Pass pid (2-arity form)
      assert {:ok, "Mock iPhone"} ==
               Cordial.with_session(conn, fn c ->
                 assert c == conn
                 Lockdown.get_value(c, key: "DeviceName")
               end)

      # Registered targets are resolved before the callback.
      assert {:ok, "com.apple.mobile.lockdown"} ==
               Cordial.with_session(name, [], fn c ->
                 assert c == conn
                 Lockdown.query_type(c)
               end)

      assert {:ok, ^conn} = Cordial.with_session({name, node()}, &{:ok, &1})

      # A second lookup between context and phase would see an unauthenticated worker.
      {:ok, replacement} = Lockdown.open("UDID-REUSE-22", endpoint: ep)
      on_exit(fn -> Lockdown.stop(replacement) end)
      via = {:via, RebindingName, {conn, replacement}}

      assert {:ok, ^conn} = Cordial.with_session(via, &{:ok, &1})

      assert {:error, %Error{reason: :not_authenticated}} =
               Cordial.with_session(via, fn _ -> flunk("replacement is unauthenticated") end)

      # Session is still alive and StopSession was NOT sent
      refute Enum.any?(MockUsbmuxd.events(mock), &match?({:stop_session, _}, &1))
      assert {:ok, "Mock iPhone"} == Lockdown.get_value(conn, key: "DeviceName")
    end

    test "rejects reusing a Lockdown server before start_session/2 and after stop_session/2 without running callback",
         %{tls: tls} do
      dev_cfg = %{id: 26, udid: "UDID-INACTIVE-26", connection_type: "USB"}

      {_tls_mock, tls_ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-INACTIVE-26" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts
        )

      {:ok, tls_conn} = Lockdown.open("UDID-INACTIVE-26", endpoint: tls_ep)
      on_exit(fn -> Lockdown.stop(tls_conn) end)

      # Before start_session/2 (:connected)
      assert {:error, %Error{reason: :not_authenticated}} =
               Cordial.with_session(tls_conn, fn _conn -> flunk("callback should not run") end)

      assert :ok == Lockdown.start_session(tls_conn)
      assert :ok == Lockdown.stop_session(tls_conn)

      # After TLS stop_session/2 (:closed)
      assert {:error, %Error{reason: :closed}} =
               Cordial.with_session(tls_conn, fn _conn -> flunk("callback should not run") end)

      # After non-TLS stop_session/2 (returns to :connected)
      {_plain_mock, plain_ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-INACTIVE-26" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{enable_session_ssl?: false}
        )

      {:ok, plain_conn} = Lockdown.open("UDID-INACTIVE-26", endpoint: plain_ep)
      on_exit(fn -> Lockdown.stop(plain_conn) end)
      assert :ok == Lockdown.start_session(plain_conn)
      assert :ok == Lockdown.stop_session(plain_conn)

      assert {:error, %Error{reason: :not_authenticated}} =
               Cordial.with_session(plain_conn, fn _conn -> flunk("callback should not run") end)
    end

    test "rejects reusing a Lockdown server after peer disconnect or during in-flight StopSession without running callback",
         %{tls: tls} do
      dev_cfg = %{id: 27, udid: "UDID-PEER-CLOSE-27", connection_type: "USB"}

      # 1. Peer closes socket after StartSession completes
      {_close_mock, close_ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-PEER-CLOSE-27" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{close_after_start_session?: true}
        )

      {:ok, closed_conn} = Lockdown.open("UDID-PEER-CLOSE-27", endpoint: close_ep)
      on_exit(fn -> Lockdown.stop(closed_conn) end)
      assert :ok == Lockdown.start_session(closed_conn)

      assert_phase(closed_conn, :closed, 2_000)

      assert {:error, %Error{reason: :closed}} =
               Cordial.with_session(closed_conn, fn _conn -> flunk("callback should not run") end)

      # 2. StopSession in flight (:stopping)
      {_stall_mock, stall_ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-PEER-CLOSE-27" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{stall_stop_session?: true}
        )

      {:ok, stopping_conn} = Lockdown.open("UDID-PEER-CLOSE-27", endpoint: stall_ep)
      on_exit(fn -> Lockdown.stop(stopping_conn) end)
      assert :ok == Lockdown.start_session(stopping_conn)

      stop_task = Task.async(fn -> Lockdown.stop_session(stopping_conn, timeout: 5_000) end)
      assert_phase(stopping_conn, :stopping, 2_000)

      assert {:error, %Error{reason: :invalid_state, detail: :stopping}} =
               Cordial.with_session(stopping_conn, fn _conn ->
                 flunk("callback should not run")
               end)

      assert :ok == Lockdown.stop(stopping_conn)
      assert {:error, %Error{reason: :closed}} = Task.await(stop_task, 5_000)
    end

    test "bounds stalled StopSession teardown by caller :timeout and cleans up ephemeral worker",
         %{tls: tls} do
      dev_cfg = %{id: 24, udid: "UDID-STALL-24", connection_type: "USB"}
      dev_struct = %Device{id: 24, udid: "UDID-STALL-24", connection_type: :usb}

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          notify: self(),
          lockdown: %{enable_session_ssl?: false, stall_stop_session?: true}
        )

      custom_sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})
      parent = self()

      result =
        Cordial.with_session(
          dev_struct,
          [endpoint: ep, pair_record: tls.pair_record, supervisor: custom_sup, timeout: 600],
          fn conn ->
            send(parent, {:worker, conn})
            assert {:ok, "Mock iPhone"} = Lockdown.get_value(conn, key: "DeviceName")
            send(parent, {:callback_returning, System.monotonic_time(:millisecond)})
            :callback_ok
          end
        )

      finished_ms = System.monotonic_time(:millisecond)
      assert result == :callback_ok
      assert_receive {:callback_returning, callback_done_ms}, 5_000
      assert finished_ms - callback_done_ms < 2_500
      assert_receive {:mock_event, {:stop_session, "MOCK-SESSION-001"}}, 5_000

      assert_receive {:worker, conn}, 5_000
      mon = Process.monitor(conn)
      assert_receive {:DOWN, ^mon, :process, ^conn, reason}, 5_000
      assert reason in [:normal, :noproc]

      Sync.assert_no_children(custom_sup)
    end

    test "skips StopSession and cleans up ephemeral worker when callback exhausts :timeout",
         %{tls: tls} do
      dev_cfg = %{id: 25, udid: "UDID-EXHAUST-25", connection_type: "USB"}
      dev_struct = %Device{id: 25, udid: "UDID-EXHAUST-25", connection_type: :usb}

      {mock, ep} =
        start_mock(
          devices: [dev_cfg],
          notify: self(),
          lockdown: %{enable_session_ssl?: false, stall_stop_session?: true}
        )

      custom_sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})
      parent = self()

      timeout_ms = 500

      result =
        Cordial.with_session(
          dev_struct,
          [
            endpoint: ep,
            pair_record: tls.pair_record,
            supervisor: custom_sup,
            timeout: timeout_ms
          ],
          fn conn ->
            send(parent, {:worker, conn})
            Process.sleep(timeout_ms + 50)
            send(parent, {:callback_returning, System.monotonic_time(:millisecond)})
            :exhausted_ok
          end
        )

      finished_ms = System.monotonic_time(:millisecond)
      assert result == :exhausted_ok
      assert_receive {:callback_returning, callback_done_ms}, 5_000
      assert finished_ms - callback_done_ms < 2_000
      refute_receive {:mock_event, {:stop_session, _}}, 50
      refute Enum.any?(MockUsbmuxd.events(mock), &match?({:stop_session, _}, &1))

      assert_receive {:worker, conn}, 5_000
      mon = Process.monitor(conn)
      assert_receive {:DOWN, ^mon, :process, ^conn, reason}, 5_000
      assert reason in [:normal, :noproc]

      Sync.assert_no_children(custom_sup)
    end
  end

  defp assert_phase(conn, expected, timeout_ms) do
    Sync.wait_until(fn -> Lockdown.phase(conn) == {:ok, expected} end, timeout_ms)
  end

  describe "with_service/3,4" do
    setup %{tls: tls} do
      caller = self()

      handler = fn mode, socket ->
        transport = if mode == :ssl, do: :ssl, else: :gen_tcp
        :ok = transport.send(socket, "hi")
        send(caller, {:service_recv, mode, transport.recv(socket, 1, 5_000)})
      end

      {_mock, endpoint} =
        start_mock(
          devices: [%{id: 30, udid: "scoped"}],
          pair_records: %{"scoped" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "plain" => %{port: 52_001, ssl?: false, handler: handler},
              "secure" => %{port: 52_002, ssl?: true, handler: handler}
            }
          }
        )

      %{endpoint: endpoint}
    end

    test "returns the callback result and closes plaintext and TLS channels", %{endpoint: ep} do
      assert {:ok, "hi"} =
               Cordial.with_service(
                 "scoped",
                 "plain",
                 [endpoint: ep],
                 &Channel.recv(&1, 2, 5_000)
               )

      assert_receive {:service_recv, :tcp, {:error, :closed}}, 5_000

      assert {:ok, device} = Cordial.device("scoped", endpoint: ep)

      assert {:error, :rejected} =
               Cordial.with_service(device, "secure", fn channel ->
                 assert {:ok, "hi"} = Channel.recv(channel, 2, 5_000)
                 {:error, :rejected}
               end)

      assert_receive {:service_recv, :ssl, {:error, :closed}}, 5_000
    end

    test "propagates callback failures and tolerates early close on a borrowed session", %{
      endpoint: ep
    } do
      {:ok, conn} = Lockdown.open("scoped", endpoint: ep)
      on_exit(fn -> Lockdown.stop(conn) end)
      :ok = Lockdown.start_session(conn)

      run = fn fun ->
        Cordial.with_service(conn, "plain", fn channel ->
          assert {:ok, "hi"} = Channel.recv(channel, 2, 5_000)
          fun.(channel)
        end)
      end

      assert_raise RuntimeError, "failed", fn -> run.(fn _ -> raise "failed" end) end
      assert_receive {:service_recv, :tcp, {:error, :closed}}, 5_000
      assert catch_throw(run.(fn _ -> throw(:cancel) end)) == :cancel
      assert_receive {:service_recv, :tcp, {:error, :closed}}, 5_000
      assert catch_exit(run.(fn _ -> exit(:done) end)) == :done
      assert_receive {:service_recv, :tcp, {:error, :closed}}, 5_000
      assert :ok = run.(&Channel.close/1)
      assert_receive {:service_recv, :tcp, {:error, :closed}}, 5_000
      assert {:ok, "Mock iPhone"} = Lockdown.get_value(conn, key: "DeviceName")
    end

    test "returns setup errors without calling the callback", %{endpoint: ep} do
      assert {:error, %Error{reason: :lockdown_error, detail: "InvalidService"}} =
               Cordial.with_service("scoped", "missing", [endpoint: ep], fn _ ->
                 flunk("callback should not run")
               end)
    end
  end

  describe "open_service/3" do
    test "port zero returns an invalid frame without a service tunnel", %{tls: tls} do
      {mock, endpoint} =
        start_mock(
          devices: [%{id: 7, udid: "aa"}],
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{services: %{"bad" => %{port: 0}}}
        )

      supervisor = start_supervised!({DynamicSupervisor, strategy: :one_for_one})
      device = %Device{id: 7}
      opts = [endpoint: endpoint, supervisor: supervisor, pair_record: tls.pair_record]
      error = Error.new(:invalid_frame, :unexpected_lockdown_response)

      assert {:error, ^error} = Cordial.open_service(device, "bad", opts)
      Sync.assert_no_children(supervisor)
      events = MockUsbmuxd.events(mock)
      assert [{:connect, 7, 62_078}] = for({:connect, _, _} = event <- events, do: event)
      assert {:stop_session, _} = List.keyfind(events, :stop_session, 0)

      assert {:ok, conn} = Lockdown.open(device, opts)
      on_exit(fn -> Lockdown.stop(conn) end)
      assert :ok = Lockdown.start_session(conn)
      assert {:error, ^error} = Lockdown.start_service(conn, "bad", [])
      assert {:ok, "Mock iPhone"} = Lockdown.get_value(conn, key: "DeviceName")
    end

    test "a TLS setup exception closes only the service tunnel", %{tls: tls} do
      service = %{port: 52_002, ssl?: true, handler: &plist_echo_handler/2}

      {_mock, endpoint} =
        start_mock(
          devices: [%{id: 7, udid: "aa"}],
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{services: %{"secure" => service}}
        )

      caller = self()

      connect = fn timeout ->
        {:ok, sock} = AlternateTransport.connect(endpoint, timeout)
        send(caller, {:opened, sock.socket})
        {:ok, sock}
      end

      opts = [endpoint: connect, transport: AlternateTransport, pair_record: tls.pair_record]
      assert {:ok, conn} = Lockdown.open(%Device{id: 7}, opts)
      on_exit(fn -> Lockdown.stop(conn) end)
      assert :ok = Lockdown.start_session(conn)
      assert_received {:opened, _lockdown_socket}

      assert_raise RuntimeError, "TLS setup failed", fn ->
        Cordial.open_service(conn, "secure", pair_record: %{"Test" => "raise"})
      end

      assert_received {:opened, socket}
      assert {:error, _} = :inet.sockname(socket)
      assert {:ok, "Mock iPhone"} = Lockdown.get_value(conn, key: "DeviceName")
    end

    test "opens plaintext and TLS services across all polymorphic target forms (%Device{}, udid, Lockdown conn)",
         %{tls: tls} do
      dev_cfg = %{id: 30, udid: "UDID-SVC-30", connection_type: "USB"}

      {mock, ep} =
        start_mock(
          listen: :tcp,
          devices: [dev_cfg],
          pair_records: %{"UDID-SVC-30" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.test.plain" => %{
                port: 52_001,
                ssl?: false,
                handler: &plist_echo_handler/2
              },
              "com.apple.test.secure" => %{
                port: 52_002,
                ssl?: true,
                handler: &plist_echo_handler/2
              }
            }
          }
        )

      # 1. UDID target -> plaintext service; channel stays usable after ephemeral session closes
      assert {:ok, %Channel{ssl?: false} = plain_ch} =
               Cordial.open_service("UDID-SVC-30", "com.apple.test.plain", endpoint: ep)

      assert {:ok, %{"Echo" => %{"Cmd" => "Hello"}, "Transport" => "tcp"}} =
               Channel.request_plist(plain_ch, %{"Cmd" => "Hello"}, 5_000)

      assert :ok == Channel.close(plain_ch)

      # 2. A discovered device reuses the TCP route without a second lookup.
      assert {:ok, dev_struct} = Cordial.device("UDID-SVC-30", endpoint: ep)
      MockUsbmuxd.clear_events(mock)

      assert {:ok, %Channel{ssl?: true} = tls_ch} =
               Cordial.open_service(dev_struct, "com.apple.test.secure")

      assert {:ok, %{"Echo" => %{"Cmd" => "Secret"}, "Transport" => "ssl"}} =
               Channel.request_plist(tls_ch, %{"Cmd" => "Secret"}, 5_000)

      assert :ok == Channel.close(tls_ch)

      events = MockUsbmuxd.events(mock)
      refute :list_devices in events
      assert {:service_tls_upgraded, 52_002} in events
      assert {:stop_session, "MOCK-SESSION-001"} in events

      # 3. Existing authenticated Cordial.Lockdown session -> opens TLS service with zero extra opts
      {:ok, conn} = Lockdown.open("UDID-SVC-30", endpoint: ep)
      on_exit(fn -> Lockdown.stop(conn) end)
      assert :ok == Lockdown.start_session(conn)

      {:ok, route} = Lockdown.context(conn)
      keys = Map.keys(route)
      refute :pair_record in keys
      MockUsbmuxd.clear_events(mock)
      # Resolving again would make the caller try to call itself.
      via = {:via, RebindingName, {conn, self()}}

      assert {:ok, %Channel{ssl?: true} = reused_ch} =
               Cordial.open_service(via, "com.apple.test.secure")

      assert {:ok, %{"Echo" => %{"Cmd" => "Reused"}, "Transport" => "ssl"}} =
               Channel.request_plist(reused_ch, %{"Cmd" => "Reused"}, 5_000)

      assert :ok == Channel.close(reused_ch)
      refute {:read_pair_record, "UDID-SVC-30"} in MockUsbmuxd.events(mock)

      # Caller's Lockdown session remains open
      assert {:ok, "Mock iPhone"} = Lockdown.get_value(conn, key: "DeviceName")
    end

    test "returns structured errors for unknown service, failed service TLS upgrade, invalid target, and dead conn",
         %{tls: tls} do
      dev_cfg = %{id: 31, udid: "UDID-SVC-ERR-31", connection_type: "USB"}

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SVC-ERR-31" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.test.bad_tls" => %{
                port: 52_099,
                ssl?: true,
                server_ssl_opts: tls.untrusted_server_ssl_opts,
                handler: &plist_echo_handler/2
              }
            }
          }
        )

      assert {:error, %Error{reason: :lockdown_error, detail: "InvalidService"}} =
               Cordial.open_service("UDID-SVC-ERR-31", "com.apple.missing", endpoint: ep)

      capture_log(fn ->
        assert {:error, %Error{reason: :tls_failed}} =
                 Cordial.open_service("UDID-SVC-ERR-31", "com.apple.test.bad_tls", endpoint: ep)
      end)

      assert_raise ArgumentError, ~r/invalid target/, fn ->
        Cordial.open_service(12_345, "com.apple.test.plain", endpoint: ep)
      end

      assert_raise FunctionClauseError, fn ->
        Cordial.open_service("UDID-SVC-ERR-31", "", endpoint: ep)
      end

      assert {:error, %Error{reason: :closed}} =
               Cordial.open_service(:unregistered_lockdown_name, "com.apple.test.plain")

      assert {:error, %Error{reason: :invalid_target}} =
               Cordial.open_service({:remote_conn, :"offline@127.0.0.1"}, "com.apple.test.plain")
    end

    test "rejects conflicting :endpoint override on a reused Lockdown session before StartService",
         %{tls: tls} do
      dev_cfg = %{id: 32, udid: "UDID-EP-32", connection_type: "USB"}

      {mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-EP-32" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.test.plain" => %{
                port: 52_100,
                ssl?: false,
                handler: &plist_echo_handler/2
              }
            }
          }
        )

      {:ok, conn} = Lockdown.open("UDID-EP-32", endpoint: ep)
      on_exit(fn -> Lockdown.stop(conn) end)
      assert :ok == Lockdown.start_session(conn)
      MockUsbmuxd.clear_events(mock)

      other_ep = {:local, "/tmp/other_usbmuxd.sock"}

      assert_raise ArgumentError, ~r/invalid :endpoint option/, fn ->
        Cordial.open_service(conn, "com.apple.test.plain", endpoint: other_ep)
      end

      assert_raise ArgumentError, ~r/invalid :transport option/, fn ->
        Cordial.open_service(conn, "com.apple.test.plain", transport: FakeTransport)
      end

      refute Enum.any?(MockUsbmuxd.events(mock), &match?({:lockdown, "StartService", _, _}, &1))
    end

    test "open_service/3 rejects a conflicting :endpoint override before StartService" do
      device = %Device{id: 33, udid: "UDID-OVERRIDE-33", connection_type: :usb}
      override_ep = {:tcp, "192.0.2.10", 27_015}

      server =
        start_supervised!(
          {Cordial.IntegrationTest.FakeLockdown,
           %{
             device: device,
             endpoint: {:local, "/var/run/usbmuxd"},
             transport: Cordial.IntegrationTest.NoConnectTransport
           }}
        )

      assert_raise ArgumentError, ~r/invalid :endpoint option/, fn ->
        Cordial.open_service(server, "com.apple.test.plain", endpoint: override_ep)
      end

      refute_received {:unexpected_connect, _}
    end
  end

  defmodule NoConnectTransport do
    def connect(endpoint, _timeout) do
      send(self(), {:unexpected_connect, endpoint})
      {:error, :unexpected_connect}
    end
  end

  # Answers only `Cordial.Lockdown.context/2`'s `:meta` call.
  defmodule FakeLockdown do
    use GenServer

    def start_link(meta), do: GenServer.start_link(__MODULE__, meta)

    @impl GenServer
    def init(meta), do: {:ok, meta}

    @impl GenServer
    def handle_call(:meta, _from, meta), do: {:reply, {:ok, meta}, meta}
  end
end
