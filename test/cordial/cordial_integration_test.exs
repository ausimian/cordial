defmodule Cordial.IntegrationTest do
  use ExUnit.Case, async: true

  import ExUnit.CaptureLog

  alias Cordial.{Channel, Device, Error, Lockdown}
  alias Cordial.Test.MockUsbmuxd
  alias Cordial.Wire.LengthFrame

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
      assert {:error, %Error{reason: :invalid_option, detail: {:port, 70_000}}} =
               Cordial.connect(dev_struct, 70_000, endpoint: ep)
    end
  end

  describe "with_session/3" do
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
      assert DynamicSupervisor.which_children(custom_sup) == []
      assert {:stop_session, "MOCK-SESSION-001"} in MockUsbmuxd.events(mock)

      # Exception inside callback still sends StopSession and cleans up worker
      MockUsbmuxd.clear_events(mock)

      assert_raise RuntimeError, "boom", fn ->
        Cordial.with_session(dev_struct, [endpoint: ep, supervisor: custom_sup], fn conn ->
          assert {:ok, "Mock iPhone"} = Lockdown.get_value(conn, key: "DeviceName")
          raise "boom"
        end)
      end

      assert DynamicSupervisor.which_children(custom_sup) == []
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

      assert DynamicSupervisor.which_children(custom_sup) == []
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
      assert DynamicSupervisor.which_children(custom_sup) == []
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

      # Pass registered atom name
      assert {:ok, "com.apple.mobile.lockdown"} ==
               Cordial.with_session(name, [], fn c ->
                 assert c == name
                 Lockdown.query_type(c)
               end)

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

      {mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-STALL-24" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{stall_stop_session?: true}
        )

      custom_sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})
      parent = self()

      started_ms = System.monotonic_time(:millisecond)

      result =
        Cordial.with_session(
          "UDID-STALL-24",
          [endpoint: ep, supervisor: custom_sup, timeout: 500],
          fn conn ->
            send(parent, {:worker, conn})
            assert {:ok, "Mock iPhone"} = Lockdown.get_value(conn, key: "DeviceName")
            :callback_ok
          end
        )

      elapsed_ms = System.monotonic_time(:millisecond) - started_ms

      assert result == :callback_ok
      assert elapsed_ms < 1_500
      assert {:stop_session, "MOCK-SESSION-001"} in MockUsbmuxd.events(mock)

      assert_receive {:worker, conn}, 5_000
      mon = Process.monitor(conn)

      if Process.alive?(conn) do
        assert_receive {:DOWN, ^mon, :process, ^conn, :normal}, 5_000
      else
        Process.demonitor(mon, [:flush])
      end

      assert_no_children(custom_sup, 1_000)
    end

    test "skips StopSession and cleans up ephemeral worker when callback exhausts :timeout",
         %{tls: tls} do
      dev_cfg = %{id: 25, udid: "UDID-EXHAUST-25", connection_type: "USB"}

      {mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-EXHAUST-25" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{stall_stop_session?: true}
        )

      custom_sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})
      parent = self()

      started_ms = System.monotonic_time(:millisecond)

      result =
        Cordial.with_session(
          "UDID-EXHAUST-25",
          [endpoint: ep, supervisor: custom_sup, timeout: 500],
          fn conn ->
            send(parent, {:worker, conn})
            Process.sleep(600)
            :exhausted_ok
          end
        )

      elapsed_ms = System.monotonic_time(:millisecond) - started_ms

      assert result == :exhausted_ok
      assert elapsed_ms < 1_500
      refute Enum.any?(MockUsbmuxd.events(mock), &match?({:stop_session, _}, &1))

      assert_receive {:worker, conn}, 5_000
      mon = Process.monitor(conn)

      if Process.alive?(conn) do
        assert_receive {:DOWN, ^mon, :process, ^conn, :normal}, 5_000
      else
        Process.demonitor(mon, [:flush])
      end

      assert_no_children(custom_sup, 1_000)
    end
  end

  defp assert_phase(conn, expected, timeout_ms) do
    deadline = System.monotonic_time(:millisecond) + timeout_ms
    do_assert_phase(conn, expected, deadline)
  end

  defp do_assert_phase(conn, expected, deadline) do
    case Lockdown.phase(conn) do
      {:ok, ^expected} ->
        :ok

      other ->
        if System.monotonic_time(:millisecond) < deadline do
          Process.sleep(5)
          do_assert_phase(conn, expected, deadline)
        else
          assert other == {:ok, expected}
        end
    end
  end

  defp assert_no_children(sup, timeout_ms) do
    deadline = System.monotonic_time(:millisecond) + timeout_ms
    do_assert_no_children(sup, deadline)
  end

  defp do_assert_no_children(sup, deadline) do
    case DynamicSupervisor.which_children(sup) do
      [] ->
        :ok

      children ->
        if System.monotonic_time(:millisecond) < deadline do
          Process.sleep(5)
          do_assert_no_children(sup, deadline)
        else
          assert children == []
        end
    end
  end

  describe "open_service/3" do
    test "opens plaintext and TLS services across all polymorphic target forms (%Device{}, udid, Lockdown conn)",
         %{tls: tls} do
      dev_cfg = %{id: 30, udid: "UDID-SVC-30", connection_type: "USB"}
      dev_struct = %Device{id: 30, udid: "UDID-SVC-30", connection_type: :usb}

      {mock, ep} =
        start_mock(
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

      # 2. %Device{} target -> TLS service (skips ListDevices)
      MockUsbmuxd.clear_events(mock)

      assert {:ok, %Channel{ssl?: true} = tls_ch} =
               Cordial.open_service(dev_struct, "com.apple.test.secure", endpoint: ep)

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

      assert {:ok, %Channel{ssl?: true} = reused_ch} =
               Cordial.open_service(conn, "com.apple.test.secure")

      assert {:ok, %{"Echo" => %{"Cmd" => "Reused"}, "Transport" => "ssl"}} =
               Channel.request_plist(reused_ch, %{"Cmd" => "Reused"}, 5_000)

      assert :ok == Channel.close(reused_ch)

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

      assert {:error, %Error{reason: :invalid_target}} =
               Cordial.open_service(12345, "com.apple.test.plain", endpoint: ep)

      assert {:error, %Error{reason: :invalid_argument}} =
               Cordial.open_service("UDID-SVC-ERR-31", "", endpoint: ep)

      assert {:error, %Error{reason: :closed}} =
               Cordial.open_service(:unregistered_lockdown_name, "com.apple.test.plain")

      assert {:error, %Error{reason: :closed}} =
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

      assert {:error, %Error{reason: :invalid_option, detail: {:endpoint, ^other_ep}}} =
               Cordial.open_service(conn, "com.apple.test.plain", endpoint: other_ep)

      refute Enum.any?(MockUsbmuxd.events(mock), &match?({:lockdown, "StartService", _, _}, &1))
    end

    test "rejects remote Lockdown sessions using node-local endpoints before StartService" do
      remote_node = :"remote@example.com"
      remote_conn_pid = fake_remote_pid(remote_node)
      device = %Device{id: 33, udid: "UDID-REMOTE-33", connection_type: :usb}

      node_local_endpoints = [
        {:local, "/var/run/usbmuxd"},
        {:tcp, {127, 0, 0, 1}, 27_015},
        {:tcp, "127.0.1.1", 27_015},
        {:tcp, ~c"127.0.0.1", 27_015},
        {:tcp, {0, 0, 0, 0}, 27_015},
        {:tcp, "0.0.0.0", 27_015},
        {:tcp, {0, 0, 0, 0, 0, 0, 0, 1}, 27_015},
        {:tcp, "::1", 27_015},
        {:tcp, "::", 27_015},
        {:tcp, "::ffff:127.0.0.1", 27_015},
        {:tcp, "localhost", 27_015},
        {:tcp, "LOCALHOST.", 27_015},
        {:tcp, "sub.localhost", 27_015},
        {:tcp, ~c"localhost", 27_015}
      ]

      for ep <- node_local_endpoints do
        server =
          start_fake_remote_lockdown!(%{
            conn: remote_conn_pid,
            device: device,
            endpoint: ep,
            transport: Cordial.IntegrationTest.NoConnectTransport,
            pair_record: nil
          })

        # Reaching StartService on the unreachable remote_conn_pid would fail with :closed,
        # so receiving :invalid_target proves rejection happens before StartService.
        assert {:error,
                %Error{
                  reason: :invalid_target,
                  detail: {:remote_local_endpoint, ^remote_node, ^ep}
                }} =
                 Cordial.open_service(server, "com.apple.test.plain")

        # Passing the same node-local :endpoint explicitly is still rejected.
        assert {:error,
                %Error{
                  reason: :invalid_target,
                  detail: {:remote_local_endpoint, ^remote_node, ^ep}
                }} =
                 Cordial.open_service(server, "com.apple.test.plain", endpoint: ep)
      end

      # Explicit conflicting :endpoint override still reports :invalid_option before StartService.
      local_ep = {:local, "/var/run/usbmuxd"}
      override_ep = {:tcp, "192.0.2.10", 27_015}

      server =
        start_fake_remote_lockdown!(%{
          conn: remote_conn_pid,
          device: device,
          endpoint: local_ep,
          transport: Cordial.IntegrationTest.NoConnectTransport,
          pair_record: nil
        })

      assert {:error, %Error{reason: :invalid_option, detail: {:endpoint, ^override_ep}}} =
               Cordial.open_service(server, "com.apple.test.plain", endpoint: override_ep)

      refute_received {:unexpected_connect, _}
    end

    test "allows remote Lockdown sessions with non-local TCP endpoints to reach StartService" do
      remote_node = :"remote@example.com"
      remote_conn_pid = fake_remote_pid(remote_node)
      device = %Device{id: 34, udid: "UDID-REMOTE-34", connection_type: :usb}

      routable_endpoints = [
        {:tcp, {192, 0, 2, 10}, 27_015},
        {:tcp, "192.0.2.10", 27_015},
        {:tcp, "usbmux.example.internal", 27_015},
        {:tcp, "localhost.example.com", 27_015},
        {:tcp, "notlocalhost", 27_015}
      ]

      for ep <- routable_endpoints do
        server =
          start_fake_remote_lockdown!(%{
            conn: remote_conn_pid,
            device: device,
            endpoint: ep,
            transport: Cordial.IntegrationTest.NoConnectTransport,
            pair_record: nil
          })

        # Passes endpoint validation and attempts StartService on the unreachable remote_conn_pid.
        assert {:error, %Error{reason: :closed}} =
                 Cordial.open_service(server, "com.apple.test.plain")
      end
    end
  end

  defmodule NoConnectTransport do
    def connect(endpoint) do
      send(self(), {:unexpected_connect, endpoint})
      {:error, :unexpected_connect}
    end
  end

  defmodule FakeRemoteLockdown do
    use GenServer

    def start_link(ctx), do: GenServer.start_link(__MODULE__, ctx)

    @impl GenServer
    def init(ctx), do: {:ok, ctx}

    @impl GenServer
    def handle_call(:context, _from, ctx), do: {:reply, {:ok, ctx}, ctx}
  end

  defp start_fake_remote_lockdown!(ctx) do
    start_supervised!(
      Supervisor.child_spec(
        {FakeRemoteLockdown, ctx},
        id: {:fake_remote_lockdown, System.unique_integer([:positive])}
      )
    )
  end

  defp fake_remote_pid(node_name) when is_atom(node_name) do
    node_bin = Atom.to_string(node_name)

    :erlang.binary_to_term(
      <<131, 88, 118, byte_size(node_bin)::unsigned-big-16, node_bin::binary, 1::unsigned-big-32,
        0::unsigned-big-32, 1::unsigned-big-32>>
    )
  end
end
