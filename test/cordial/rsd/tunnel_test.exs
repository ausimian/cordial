defmodule Cordial.RSD.TunnelTest do
  use ExUnit.Case, async: true

  @compile {:no_warn_undefined, [SmolNet]}

  alias Cordial.{Device, Error}
  alias Cordial.RSD.Tunnel
  alias Cordial.Transport.SmolNet, as: SmolNetTransport

  describe "option, endpoint, and error validation (with or without :smolnet)" do
    test "rejects unknown options, invalid endpoints, supervisor injection, and protected stack_opts before I/O" do
      device = %Device{id: 1, udid: "UDID-OPT-CHECK", connection_type: :usb}

      for bad_opts <- [
            [unknown_opt: true],
            [supervisor: Cordial.RSD.Supervisor],
            [channel: :not_allowed],
            [endpoint: :not_an_endpoint],
            [endpoint: {:tcp, "127.0.0.1", 0}],
            [endpoint: {:local, ""}],
            [mtu: 1_279],
            [mtu: 65_536],
            [consumer: :not_a_pid],
            [stack_opts: [egress: {self(), :ref}]],
            [stack_opts: [routes: []]],
            [stack_opts: [addresses: []]],
            [stack_opts: [mtu: 1_500]],
            [stack_opts: [link_down: :mark_down]],
            [stack_opts: [egress_credit: :infinity]],
            [stack_opts: [egress_credit: {0, 4_096}]],
            [stack_opts: [egress_credit: {4, 0}]],
            [stack_opts: [egress_credit: {4, 4_096}, link_down: :mark_down]],
            [stack_opts: :not_a_list]
          ] do
        assert_raise ArgumentError, fn -> Tunnel.open(device, bad_opts) end
      end

      assert_raise ArgumentError, fn -> Tunnel.open("UDID-OPT-CHECK", endpoint: :bad) end
      assert_raise ArgumentError, fn -> Tunnel.open(:invalid_target) end

      assert Exception.message(Error.new(:tunnel_error, :smolnet_unavailable)) =~ ":smolnet"
      assert Exception.message(Error.new(:tunnel_error, :smolnet_not_started)) =~ ":smolnet"
      assert Exception.message(Error.new(:transport_error, :smolnet_unavailable)) =~ ":smolnet"
      assert Exception.message(Error.new(:transport_error, :smolnet_not_started)) =~ ":smolnet"
    end
  end

  if SmolNetTransport.available?() do
    alias Cordial.{Channel, Lockdown}
    alias Cordial.Test.{MockCoreDeviceProxy, MockUsbmuxd, Sync}
    alias Cordial.Transport.Socket

    defmodule ScriptedProxyTransport do
      @behaviour Cordial.Transport

      @impl true
      def connect({endpoint, ctrl}, timeout) do
        mode = Agent.get(ctrl, & &1)

        case Socket.connect(endpoint, timeout) do
          {:ok, sock} -> {:ok, {sock, mode, ctrl}}
          {:error, reason} -> {:error, reason}
        end
      end

      @impl true
      def send({sock, _mode, ctrl}, payload, timeout) do
        case Agent.get(ctrl, & &1) do
          {:pause_egress, notify_pid, gate_agent} ->
            if Agent.get(gate_agent, & &1) do
              ref = make_ref()
              Kernel.send(notify_pid, {:egress_paused, self(), ref})

              receive do
                {:resume_egress, ^ref} -> :ok
              end
            end

            Socket.send(sock, payload, timeout)

          {:record_writes, notify_pid} ->
            Kernel.send(notify_pid, {:proxy_write, IO.iodata_length(payload)})
            Socket.send(sock, payload, timeout)

          _other ->
            Socket.send(sock, payload, timeout)
        end
      end

      @impl true
      def recv({sock, _mode, _ctrl}, len, timeout), do: Socket.recv(sock, len, timeout)

      @impl true
      def setopts({sock, _mode, ctrl}, opts) do
        case Agent.get(ctrl, & &1) do
          {:stall_setopts, notify_pid} ->
            Kernel.send(notify_pid, {:setopts_stalled, self()})
            Process.sleep(:infinity)

          {:pause_setopts, notify_pid} ->
            ref = make_ref()
            Kernel.send(notify_pid, {:setopts_paused, self(), ref})

            receive do
              {:resume_setopts, ^ref} -> Socket.setopts(sock, opts)
            end

          {:error_setopts, err} ->
            {:error, err}

          _other ->
            Socket.setopts(sock, opts)
        end
      end

      @impl true
      def controlling_process({sock, _mode, ctrl}, pid) do
        case Agent.get(ctrl, & &1) do
          {:pause_after_transfer, notify_pid} ->
            case Socket.controlling_process(sock, pid) do
              :ok ->
                Kernel.send(notify_pid, {:ownership_transferred, pid, self()})
                Process.sleep(:infinity)

              other ->
                other
            end

          _other ->
            Socket.controlling_process(sock, pid)
        end
      end

      @impl true
      def upgrade_tls({sock, mode, ctrl}, creds, timeout) do
        case Socket.upgrade_tls(sock, creds, timeout) do
          {:ok, upgraded} -> {:ok, {upgraded, mode, ctrl}}
          {:error, reason} -> {:error, reason}
        end
      end

      @impl true
      def close({sock, _mode, _ctrl}), do: Socket.close(sock)

      @impl true
      def close({sock, _mode, _ctrl}, timeout), do: Socket.close(sock, timeout)

      @impl true
      def handle_msg(msg, {sock, _mode, _ctrl}), do: Socket.handle_msg(msg, sock)
    end

    setup_all do
      {:ok, tls: MockUsbmuxd.tls_materials()}
    end

    defp start_proxy_mock(tls, udid, proxy_opts) do
      port = 55_000 + :rand.uniform(7_000)

      {:ok, mock} =
        MockUsbmuxd.start_link(
          devices: [%{id: 1, udid: udid, connection_type: "USB", product_id: 4776}],
          pair_records: %{udid => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              Tunnel.service_name() => %{
                port: port,
                ssl?: true,
                handler: MockCoreDeviceProxy.handler(proxy_opts)
              }
            }
          }
        )

      on_exit(fn -> MockUsbmuxd.stop(mock) end)
      {mock, MockUsbmuxd.endpoint(mock)}
    end

    defp assert_echo_over_tunnel(tunnel, payload) do
      assert {:ok, ch} = Tunnel.connect(tunnel, tunnel.rsd_port, 5_000)

      try do
        assert :ok == Channel.send(ch, payload, 5_000)
        assert {:ok, ^payload} = Channel.recv(ch, byte_size(payload), 5_000)
      after
        :ok = Channel.close(ch)
      end
    end

    describe "opening via Device, UDID, and borrowed Session" do
      test "opens CoreDeviceProxy tunnel for UDID, discovered Device (with route check), and borrowed Session",
           %{tls: tls} do
        udid = "00008120-TARGETS-TEST"
        {_mock, ep} = start_proxy_mock(tls, udid, notify: self())

        # 1. UDID target
        assert {:ok, %Tunnel{} = t_udid} = Tunnel.open(udid, endpoint: ep, timeout: 10_000)
        assert_receive {:proxy_handshake, 65_535}, 2_000
        assert_receive {:proxy_started, _proxy_pid, _device_stack}, 2_000
        assert t_udid.mtu == 16_000
        assert t_udid.rsd_port == 58_783
        assert_echo_over_tunnel(t_udid, "via-udid")
        assert :ok == Tunnel.stop(t_udid)
        assert_receive {:proxy_closed, _}, 2_000

        # 2. Discovered Device retains origin route; conflicting override raises before I/O
        assert {:ok, %Device{origin: %{endpoint: ^ep}} = discovered} =
                 Cordial.device(udid, endpoint: ep)

        assert_raise ArgumentError, fn ->
          Tunnel.open(discovered, endpoint: {:local, "/tmp/other-usbmuxd.sock"})
        end

        assert {:ok, %Tunnel{} = t_dev} = Tunnel.open(discovered, timeout: 10_000)
        assert_echo_over_tunnel(t_dev, "via-device")
        assert :ok == Tunnel.stop(t_dev)
        assert_receive {:proxy_closed, _}, 2_000

        # 3. Unauthenticated Lockdown.Conn returns :not_authenticated
        assert {:ok, conn} = Lockdown.connect(udid, endpoint: ep)
        assert {:error, %Error{reason: :not_authenticated}} = Tunnel.open(conn)

        # 4. Borrowed Cordial.Session preserves route checks, credentials, and session owner
        assert {:ok, session} = Lockdown.start_session(conn)
        on_exit(fn -> Lockdown.close(session) end)

        # Conflicting endpoint or disallowed ephemeral-only opts raise before I/O
        assert_raise ArgumentError, fn ->
          Tunnel.open(session, endpoint: {:local, "/tmp/other.sock"})
        end

        assert_raise ArgumentError, fn -> Tunnel.open(session, host_id: "override") end
        assert_raise ArgumentError, fn -> Tunnel.open(session, system_buid: "override") end
        assert_raise ArgumentError, fn -> Tunnel.open(session, max_frame_size: 4096) end

        # Repeated opens on the same borrowed session succeed and leave session open
        assert {:ok, %Tunnel{} = t_sess1} =
                 Tunnel.open(session, pair_record: tls.pair_record, timeout: 10_000)

        assert_echo_over_tunnel(t_sess1, "via-session-1")
        assert :ok == Tunnel.stop(t_sess1)
        assert_receive {:proxy_closed, _}, 2_000

        # Session is still open and usable after the tunnel stops
        assert {:ok, "Mock iPhone"} = Lockdown.get_value(session, key: "DeviceName")

        assert {:ok, %Tunnel{} = t_sess2} = Tunnel.open(session, timeout: 10_000)
        assert_echo_over_tunnel(t_sess2, "via-session-2")
        assert :ok == Tunnel.stop(t_sess2)
        assert_receive {:proxy_closed, _}, 2_000
        assert {:ok, "Mock iPhone"} = Lockdown.get_value(session, key: "DeviceName")
      end
    end

    describe "active-once delivery, bounded egress credit, and non-blocking ingress" do
      test "configures bounded egress credit and completes bidirectional burst under severe credit exhaustion",
           %{tls: tls} do
        udid = "00008120-CREDIT-EXHAUST"
        {_mock, ep} = start_proxy_mock(tls, udid, notify: self())

        # Tiny credit (1 packet / 1500 bytes) + 1 output packet queue forces continuous
        # credit exhaustion and pending_ingress during bidirectional TCP traffic.
        assert {:ok, %Tunnel{} = tunnel} =
                 Tunnel.open(udid,
                   endpoint: ep,
                   mtu: 1_280,
                   stack_opts: [egress_credit: {1, 1_500}, limits: %{output_packets: 1}],
                   timeout: 10_000
                 )

        assert {:ok, info} = SmolNet.stack_info(tunnel.stack)
        assert info.link_status == :up
        assert info.native.result.egress_credit == %{packets: 1, bytes: 1_500}

        # Run a 64 KiB bidirectional transfer across two concurrent streams over the
        # credit-starved tunnel: would deadlock immediately if ingress ran on the
        # worker responsible for returning egress credit.
        payload = :crypto.strong_rand_bytes(64 * 1024)

        tasks =
          for _ <- 1..2 do
            Task.async(fn ->
              assert {:ok, ch} = Tunnel.connect(tunnel, tunnel.rsd_port, 5_000)

              try do
                reader = Task.async(fn -> Channel.recv(ch, byte_size(payload), 10_000) end)
                assert :ok == Channel.send(ch, payload, 10_000)
                assert {:ok, ^payload} = Task.await(reader, 10_000)
              after
                :ok = Channel.close(ch)
              end
            end)
          end

        Enum.each(tasks, &Task.await(&1, 15_000))
        assert :ok == Tunnel.stop(tunnel)
      end

      test "ingress waiting on exhausted egress credit does not block the worker from granting credit",
           %{tls: tls} do
        udid = "00008120-CREDIT-NONBLOCK"
        test_pid = self()

        # Server immediately floods data back as soon as it receives a trigger byte,
        # producing a burst of inbound IPv6 packets that require TCP ACKs (egress).
        flood_server = fn sock ->
          {:ok, "go"} = :gen_tcp.recv(sock, 2, 5_000)
          :ok = :gen_tcp.send(sock, :binary.copy(<<0x5A>>, 24 * 1024))
          {:ok, "ack"} = :gen_tcp.recv(sock, 3, 5_000)
          :ok = :gen_tcp.send(sock, "done")
        end

        {_mock, ep} =
          start_proxy_mock(tls, udid,
            notify: test_pid,
            server_handler: flood_server
          )

        ctrl = start_supervised!({Agent, fn -> :normal end}, id: make_ref())
        gate = start_supervised!({Agent, fn -> false end}, id: make_ref())

        assert {:ok, %Tunnel{} = tunnel} =
                 Tunnel.open(udid,
                   endpoint: {ep, ctrl},
                   transport: ScriptedProxyTransport,
                   mtu: 1_280,
                   stack_opts: [egress_credit: {1, 1_500}, limits: %{output_packets: 1}],
                   timeout: 10_000
                 )

        assert {:ok, ch} = Tunnel.connect(tunnel, tunnel.rsd_port, 5_000)

        # Enable the egress pause gate right before triggering the server flood.
        Agent.update(gate, fn _ -> true end)
        Agent.update(ctrl, fn _ -> {:pause_egress, test_pid, gate} end)

        sender = Task.async(fn -> Channel.send(ch, "go", 5_000) end)

        # First outbound egress batch hits the pause gate while holding the sole credit.
        assert_receive {:egress_paused, worker_pid, ref1}, 5_000
        assert worker_pid == tunnel.pid

        # Release the "go" segment so the server starts flooding inbound packets while
        # subsequent ACKs pause at the gate and exhaust egress credit to 0.
        send(worker_pid, {:resume_egress, ref1})
        assert :ok == Task.await(sender, 5_000)

        # Wait for the next egress pause (credit is now 0 while inbound flood packets arrive!)
        assert_receive {:egress_paused, ^worker_pid, ref2}, 5_000
        assert {:ok, info} = SmolNet.stack_info(tunnel.stack)
        assert info.native.result.egress_credit.packets == 0

        # Disable gate and release: worker immediately finishes sending, grants credit,
        # unblocks ingress feeder, and the entire flood + follow-up exchange completes.
        Agent.update(gate, fn _ -> false end)
        send(worker_pid, {:resume_egress, ref2})

        assert {:ok, data} = Channel.recv(ch, 24 * 1024, 10_000)
        assert byte_size(data) == 24 * 1024
        assert :ok == Channel.send(ch, "ack", 5_000)
        assert {:ok, "done"} == Channel.recv(ch, 4, 5_000)

        assert :ok == Channel.close(ch)
        assert :ok == Tunnel.stop(tunnel)
      end
    end

    describe "proxy write size" do
      # CoreDeviceProxy loses data from writes larger than about 8 KiB. An MTU
      # above that limit means a single packet has to be split as well.
      test "delivers a bulk upload intact in writes of at most 8 KiB", %{tls: tls} do
        udid = "00008120-WRITE-CAP"
        payload = :crypto.strong_rand_bytes(256 * 1024)

        digest_server = fn sock ->
          {:ok, data} = :gen_tcp.recv(sock, byte_size(payload), 10_000)
          :ok = :gen_tcp.send(sock, :crypto.hash(:sha256, data))
        end

        {_mock, ep} = start_proxy_mock(tls, udid, server_handler: digest_server)
        test_pid = self()
        ctrl = start_supervised!({Agent, fn -> {:record_writes, test_pid} end})

        assert {:ok, %Tunnel{mtu: 16_000} = tunnel} =
                 Tunnel.open(udid,
                   endpoint: {ep, ctrl},
                   transport: ScriptedProxyTransport,
                   mtu: 16_000,
                   timeout: 10_000
                 )

        assert {:ok, ch} = Tunnel.connect(tunnel, tunnel.rsd_port, 5_000)
        assert :ok == Channel.send(ch, payload, 10_000)
        assert {:ok, :crypto.hash(:sha256, payload)} == Channel.recv(ch, 32, 10_000)

        assert :ok == Channel.close(ch)
        assert :ok == Tunnel.stop(tunnel)

        sizes = collect_proxy_writes([])
        assert Enum.sum(sizes) > byte_size(payload)
        assert Enum.max(sizes) <= 8_192
      end

      defp collect_proxy_writes(acc) do
        receive do
          {:proxy_write, size} -> collect_proxy_writes([size | acc])
        after
          0 -> acc
        end
      end
    end

    describe "failed setup and coalesced post-handshake packets" do
      for {mode, expected_reason} <- [
            {:bad_magic, :invalid_frame},
            {:bad_json, :invalid_frame},
            {:bad_netmask, :tunnel_error},
            {:bad_mtu, :tunnel_error},
            {:bad_port, :tunnel_error},
            {:close_before_reply, :closed}
          ] do
        test "cleans up proxy channel on CDTunnel #{mode} failure", %{tls: tls} do
          udid = "00008120-FAIL-#{unquote(mode)}"

          {_mock, ep} =
            start_proxy_mock(tls, udid,
              notify: self(),
              handshake_mode: unquote(mode)
            )

          assert {:error, %Error{reason: unquote(expected_reason)}} =
                   Tunnel.open(udid, endpoint: ep, timeout: 5_000)

          assert_receive {:proxy_closed, _}, 2_000
        end
      end

      test "times out stalled CDTunnel handshake and closes proxy channel", %{tls: tls} do
        udid = "00008120-HANDSHAKE-TIMEOUT"

        {_mock, ep} =
          start_proxy_mock(tls, udid,
            notify: self(),
            handshake_mode: :stall
          )

        assert {:error, %Error{reason: :timeout}} =
                 Tunnel.open(udid, endpoint: ep, timeout: 2_000)

        assert_receive {:proxy_stalled, proxy_pid}, 2_000
        send(proxy_pid, :force_close)
        assert_receive {:proxy_closed, _}, 2_000
      end

      test "preserves IPv6 packet bytes coalesced immediately after serverHandshakeResponse", %{
        tls: tls
      } do
        udid = "00008120-COALESCED-IPV6"

        # Split a valid minimal 40-byte IPv6 packet (version 6, payload length 0) into two
        # 20-byte halves. Coalesce the first half directly onto serverHandshakeResponse and
        # inject the second half (whose leading nibble is 0, NOT 6) afterwards. If Tunnel.open/2
        # dropped or over-read the coalesced prefix, injecting second_half would immediately fail
        # IPv6 framing and tear down the tunnel.
        coalesced_ipv6 = <<6::4, 0::28, 0::16, 59::8, 64::8, 0::128, 0::128>>
        <<first_half::binary-size(20), second_half::binary-size(20)>> = coalesced_ipv6

        {_mock, ep} =
          start_proxy_mock(tls, udid,
            notify: self(),
            handshake_mode: {:coalesce_after_handshake, first_half}
          )

        assert {:ok, %Tunnel{} = tunnel} = Tunnel.open(udid, endpoint: ep, timeout: 10_000)
        assert_receive {:proxy_started, proxy_pid, _device_stack}, 2_000

        send(proxy_pid, {:inject_raw, second_half})

        # Confirm the reassembled packet was ingested BEFORE opening any TCP connection.
        assert :ok == wait_for_processed_ingress(tunnel.stack, 1, 100)
        assert Tunnel.alive?(tunnel)
        assert_echo_over_tunnel(tunnel, "after-coalesced")
        assert :ok == Tunnel.stop(tunnel)
      end

      defp wait_for_processed_ingress(_stack, _min_count, 0), do: :timeout

      defp wait_for_processed_ingress(stack, min_count, attempts) do
        case SmolNet.stack_info(stack) do
          {:ok, %{processed_ingress: count}} when count >= min_count ->
            :ok

          _other ->
            Process.sleep(10)
            wait_for_processed_ingress(stack, min_count, attempts - 1)
        end
      end

      test "closes proxy channel and stops worker when SmolNet.start_stack fails", %{tls: tls} do
        udid = "00008120-SMOL-START-FAIL"
        {_mock, ep} = start_proxy_mock(tls, udid, notify: self())

        # Invalid limits value causes SmolNet.start_stack/1 to fail inside attach
        assert {:error, %Error{reason: :tunnel_error, detail: {:smolnet_start_failed, _}}} =
                 Tunnel.open(udid,
                   endpoint: ep,
                   stack_opts: [limits: %{sockets: 999_999}],
                   timeout: 5_000
                 )

        assert_receive {:proxy_closed, _}, 2_000
      end

      test "stops SmolNet stack and closes proxy channel when setopts fails during attach", %{
        tls: tls
      } do
        udid = "00008120-SETOPTS-FAIL"
        {_mock, ep} = start_proxy_mock(tls, udid, notify: self())
        ctrl = start_supervised!({Agent, fn -> {:error_setopts, :econnreset} end}, id: make_ref())

        assert {:error, %Error{reason: :transport_error, detail: :econnreset}} =
                 Tunnel.open(udid,
                   endpoint: {ep, ctrl},
                   transport: ScriptedProxyTransport,
                   timeout: 5_000
                 )

        assert_receive {:proxy_closed, _}, 2_000
      end
    end

    describe "stalled handoff and opener/consumer lifetime" do
      test "reaps worker and closes channel when opener dies after controlling_process before attach",
           %{tls: tls} do
        udid = "00008120-OPENER-DIE-PRE-ATTACH"
        test_pid = self()
        {_mock, ep} = start_proxy_mock(tls, udid, notify: test_pid)

        ctrl =
          start_supervised!({Agent, fn -> {:pause_after_transfer, test_pid} end}, id: make_ref())

        consumer =
          spawn_link(fn ->
            receive do: (:stop -> :ok)
          end)

        opener =
          spawn(fn ->
            Tunnel.open(udid,
              endpoint: {ep, ctrl},
              transport: ScriptedProxyTransport,
              consumer: consumer,
              timeout: 10_000
            )
          end)

        assert_receive {:ownership_transferred, worker_pid, ^opener}, 5_000
        worker_mon = Sync.monitor_registered(worker_pid)

        Process.exit(opener, :kill)

        assert_receive {:DOWN, ^worker_mon, :process, ^worker_pid, :normal}, 2_000
        assert_receive {:proxy_closed, _}, 2_000
        send(consumer, :stop)
      end

      test "reaps worker, stack, and channel when opener dies mid-attach", %{tls: tls} do
        udid = "00008120-OPENER-DIE-MID-ATTACH"
        test_pid = self()
        {_mock, ep} = start_proxy_mock(tls, udid, notify: test_pid)
        ctrl = start_supervised!({Agent, fn -> {:pause_setopts, test_pid} end}, id: make_ref())

        consumer =
          spawn_link(fn ->
            receive do: (:stop -> :ok)
          end)

        opener =
          spawn(fn ->
            Tunnel.open(udid,
              endpoint: {ep, ctrl},
              transport: ScriptedProxyTransport,
              consumer: consumer,
              timeout: 10_000
            )
          end)

        assert_receive {:setopts_paused, worker_pid, ref}, 5_000
        worker_mon = Sync.monitor_registered(worker_pid)

        # Kill opener while attach is paused inside setopts, then resume setopts.
        Process.exit(opener, :kill)
        ref_op = Process.monitor(opener)
        assert_receive {:DOWN, ^ref_op, :process, ^opener, _}, 2_000

        send(worker_pid, {:resume_setopts, ref})

        assert_receive {:DOWN, ^worker_mon, :process, ^worker_pid, :normal}, 2_000
        assert_receive {:proxy_closed, _}, 2_000
        send(consumer, :stop)
      end

      test "kills stalled worker and tears down SmolNet stack via link_down on attach timeout", %{
        tls: tls
      } do
        udid = "00008120-ATTACH-TIMEOUT"
        test_pid = self()
        {_mock, ep} = start_proxy_mock(tls, udid, notify: test_pid)
        ctrl = start_supervised!({Agent, fn -> {:stall_setopts, test_pid} end}, id: make_ref())

        assert {:error, %Error{reason: :timeout}} =
                 Tunnel.open(udid,
                   endpoint: {ep, ctrl},
                   transport: ScriptedProxyTransport,
                   timeout: 2_000
                 )

        assert_receive {:setopts_stalled, worker_pid}, 2_000
        refute Process.alive?(worker_pid)
        assert_receive {:proxy_closed, _}, 2_000
      end

      test "survives opener exit once handed to separate consumer, then tears down on consumer exit",
           %{tls: tls} do
        udid = "00008120-SEPARATE-CONSUMER"
        test_pid = self()
        {_mock, ep} = start_proxy_mock(tls, udid, notify: test_pid)

        consumer =
          spawn(fn ->
            receive do: (:die -> :ok)
          end)

        {opener, opener_mon} =
          spawn_monitor(fn ->
            res = Tunnel.open(udid, endpoint: ep, consumer: consumer, timeout: 10_000)
            send(test_pid, {:opened, res})
          end)

        assert_receive {:opened, {:ok, %Tunnel{} = tunnel}}, 5_000
        assert_receive {:DOWN, ^opener_mon, :process, ^opener, :normal}, 2_000

        # Tunnel MUST survive the opener exiting because it now monitors `consumer`.
        assert Tunnel.alive?(tunnel)
        assert_echo_over_tunnel(tunnel, "after-opener-exit")

        worker_mon = Sync.monitor_registered(tunnel.pid)
        stack_mon = SmolNet.monitor(tunnel.stack)

        # Now consumer exits -> worker, stack, and proxy channel all tear down!
        send(consumer, :die)

        assert_receive {:DOWN, ^worker_mon, :process, _, :normal}, 2_000
        assert_receive {:DOWN, ^stack_mon, :process, _, _}, 2_000
        assert_receive {:proxy_closed, _}, 2_000
        assert {:error, %Error{reason: :closed}} = Tunnel.connect(tunnel, tunnel.rsd_port, 1_000)
      end

      test "controlling_process transfers consumer lifetime to new owner", %{tls: tls} do
        udid = "00008120-TRANSFER-OWNER"
        test_pid = self()
        {_mock, ep} = start_proxy_mock(tls, udid, notify: test_pid)

        {owner1, owner1_mon} =
          spawn_monitor(fn ->
            {:ok, tunnel} = Tunnel.open(udid, endpoint: ep, timeout: 10_000)
            send(test_pid, {:opened, tunnel})

            receive do
              {:transfer, new_owner} ->
                res = Tunnel.controlling_process(tunnel, new_owner)
                send(test_pid, {:transferred, res})
            end
          end)

        owner2 =
          spawn(fn ->
            receive do: (:die -> :ok)
          end)

        assert_receive {:opened, %Tunnel{} = tunnel}, 5_000

        # Non-owner cannot transfer
        assert {:error, %Error{reason: :invalid_state, detail: :not_owner}} =
                 Tunnel.controlling_process(tunnel, self())

        send(owner1, {:transfer, owner2})
        assert_receive {:transferred, :ok}, 2_000
        assert_receive {:DOWN, ^owner1_mon, :process, ^owner1, :normal}, 2_000

        # Tunnel stays alive after owner1 exits
        assert Tunnel.alive?(tunnel)
        assert_echo_over_tunnel(tunnel, "after-owner1-exit")

        worker_mon = Sync.monitor_registered(tunnel.pid)
        stack_mon = SmolNet.monitor(tunnel.stack)

        send(owner2, :die)
        assert_receive {:DOWN, ^worker_mon, :process, _, :normal}, 2_000
        assert_receive {:DOWN, ^stack_mon, :process, _, _}, 2_000
        assert_receive {:proxy_closed, _}, 2_000
      end

      test "closes proxy channel and returns :closed when consumer is already dead", %{tls: tls} do
        udid = "00008120-DEAD-CONSUMER"
        {_mock, ep} = start_proxy_mock(tls, udid, notify: self())

        {dead_consumer, mon} = spawn_monitor(fn -> :ok end)
        assert_receive {:DOWN, ^mon, :process, ^dead_consumer, :normal}, 2_000

        assert {:error, %Error{reason: :closed}} =
                 Tunnel.open(udid, endpoint: ep, consumer: dead_consumer, timeout: 5_000)

        assert_receive {:proxy_closed, _}, 2_000
      end
    end

    describe "runtime teardown (unplug, framing errors, stack failure, brutal kill)" do
      test "tears down worker and SmolNet stack on device unplug", %{tls: tls} do
        udid = "00008120-UNPLUG"
        {_mock, ep} = start_proxy_mock(tls, udid, notify: self())

        assert {:ok, %Tunnel{} = tunnel} = Tunnel.open(udid, endpoint: ep, timeout: 10_000)
        assert_receive {:proxy_started, proxy_pid, _device_stack}, 2_000

        worker_mon = Sync.monitor_registered(tunnel.pid)
        stack_mon = SmolNet.monitor(tunnel.stack)

        send(proxy_pid, :force_close)

        assert_receive {:DOWN, ^worker_mon, :process, _, :normal}, 2_000
        assert_receive {:DOWN, ^stack_mon, :process, _, _}, 2_000
        assert {:error, %Error{reason: :closed}} = Tunnel.connect(tunnel, tunnel.rsd_port, 1_000)
      end

      test "drops oversized IPv6 packet without killing tunnel, but tears down on non-IPv6 framing corruption",
           %{tls: tls} do
        udid = "00008120-BAD-IPV6"
        {_mock, ep} = start_proxy_mock(tls, udid, notify: self())

        assert {:ok, %Tunnel{} = tunnel} =
                 Tunnel.open(udid, endpoint: ep, mtu: 1_280, timeout: 10_000)

        assert_receive {:proxy_started, proxy_pid, _device_stack}, 2_000

        # Valid IPv6 packet exceeding MTU (1280): SmolNet drops it as :packet_too_large; tunnel survives!
        oversized_payload = :binary.copy(<<0>>, 2_000)

        oversized_pkt =
          <<6::4, 0::28, 2_000::16, 59::8, 64::8, 0::128, 0::128, oversized_payload::binary>>

        send(proxy_pid, {:inject_raw, oversized_pkt})

        assert_echo_over_tunnel(tunnel, "survived-oversized")

        # Corrupted version nibble (version 4 in IPv6 stream): framing error tears down tunnel
        worker_mon = Sync.monitor_registered(tunnel.pid)
        stack_mon = SmolNet.monitor(tunnel.stack)
        send(proxy_pid, {:inject_raw, <<4::4, 5::4, 0::152>>})

        assert_receive {:DOWN, ^worker_mon, :process, _, :normal}, 2_000
        assert_receive {:DOWN, ^stack_mon, :process, _, _}, 2_000
      end

      test "tears down worker and closes proxy channel when SmolNet stack stops", %{tls: tls} do
        udid = "00008120-STACK-FAIL"
        {_mock, ep} = start_proxy_mock(tls, udid, notify: self())

        assert {:ok, %Tunnel{} = tunnel} = Tunnel.open(udid, endpoint: ep, timeout: 10_000)
        worker_mon = Sync.monitor_registered(tunnel.pid)

        assert :ok == SmolNet.stop_stack(tunnel.stack)

        assert_receive {:DOWN, ^worker_mon, :process, _, :normal}, 2_000
        assert_receive {:proxy_closed, _}, 2_000
      end

      test "brutal :kill of worker stops SmolNet stack via link_down and kills linked ingress feeder",
           %{tls: tls} do
        udid = "00008120-BRUTAL-KILL"
        {_mock, ep} = start_proxy_mock(tls, udid, notify: self())

        assert {:ok, %Tunnel{} = tunnel} = Tunnel.open(udid, endpoint: ep, timeout: 10_000)
        %{ingress_pid: feeder_pid} = :sys.get_state(tunnel.pid)
        assert is_pid(feeder_pid) and Process.alive?(feeder_pid)

        worker_mon = Sync.monitor_registered(tunnel.pid)
        feeder_mon = Sync.monitor_registered(feeder_pid)
        stack_mon = SmolNet.monitor(tunnel.stack)

        Process.exit(tunnel.pid, :kill)

        assert_receive {:DOWN, ^worker_mon, :process, _, :killed}, 2_000
        assert_receive {:DOWN, ^feeder_mon, :process, ^feeder_pid, :killed}, 2_000
        assert_receive {:DOWN, ^stack_mon, :process, _, _}, 2_000
        assert_receive {:proxy_closed, _}, 2_000
      end
    end
  else
    describe "optional :smolnet absent" do
      test "returns :smolnet_unavailable without hitting usbmuxd after validating target/options" do
        device = %Device{id: 1, udid: "UDID-NO-SMOLNET", connection_type: :usb}
        missing_ep = {:local, "/tmp/nonexistent-cordial-usbmuxd.sock"}

        assert {:error, %Error{reason: :tunnel_error, detail: :smolnet_unavailable}} =
                 Tunnel.open(device, endpoint: missing_ep)

        assert {:error, %Error{reason: :tunnel_error, detail: :smolnet_unavailable}} =
                 Tunnel.open("UDID-NO-SMOLNET", endpoint: missing_ep)
      end
    end
  end
end
