defmodule Cordial.LockdownTest do
  use ExUnit.Case, async: true

  import ExUnit.CaptureLog

  alias Cordial.{Device, Error, Lockdown}
  alias Cordial.Test.{MockUsbmuxd, Sync}

  # Transport.Socket, except that controlling_process/2 in a caller that set
  # :handoff_observer reports the handoff and then blocks forever, freezing
  # Lockdown.open/2 between starting the worker and attaching the socket.
  defmodule HandoffStallTransport do
    @behaviour Cordial.Transport

    alias Cordial.Transport.Socket

    @impl true
    defdelegate connect(endpoint, timeout), to: Socket
    @impl true
    defdelegate send(sock, payload, timeout), to: Socket
    @impl true
    defdelegate recv(sock, len, timeout), to: Socket
    @impl true
    defdelegate setopts(sock, opts), to: Socket
    @impl true
    defdelegate upgrade_tls(sock, creds, timeout), to: Socket
    @impl true
    defdelegate close(sock), to: Socket
    @impl true
    defdelegate handle_msg(msg, sock), to: Socket

    @impl true
    def controlling_process(sock, pid) do
      case Process.get(:handoff_observer) do
        nil ->
          Socket.controlling_process(sock, pid)

        observer ->
          Kernel.send(observer, {:handoff_stalled, pid})
          Process.sleep(:infinity)
      end
    end
  end

  # Transport.Socket, except that connect/2 and close/1 in a caller that set
  # :socket_observer report each socket to that observer.
  defmodule SocketReportTransport do
    @behaviour Cordial.Transport

    alias Cordial.Transport.Socket

    @impl true
    def connect(endpoint, timeout) do
      with {:ok, sock} <- Socket.connect(endpoint, timeout) do
        report({:connected, sock})
        {:ok, sock}
      end
    end

    @impl true
    defdelegate send(sock, payload, timeout), to: Socket
    @impl true
    defdelegate recv(sock, len, timeout), to: Socket
    @impl true
    defdelegate setopts(sock, opts), to: Socket
    @impl true
    defdelegate controlling_process(sock, pid), to: Socket
    @impl true
    defdelegate upgrade_tls(sock, creds, timeout), to: Socket
    @impl true
    defdelegate handle_msg(msg, sock), to: Socket

    @impl true
    def close(sock) do
      report({:closed, sock})
      Socket.close(sock)
    end

    defp report(event) do
      if observer = Process.get(:socket_observer), do: Kernel.send(observer, event)
    end
  end

  setup_all do
    {:ok, tls: MockUsbmuxd.tls_materials()}
  end

  defp start_mock(opts) do
    {:ok, mock} = MockUsbmuxd.start_link(opts)
    on_exit(fn -> MockUsbmuxd.stop(mock) end)
    {mock, MockUsbmuxd.endpoint(mock)}
  end

  defp start_silent_endpoint do
    path = Sync.temp_socket_path("cordial_silent")
    File.rm(path)

    {:ok, lsock} =
      :gen_tcp.listen(0, [
        :binary,
        {:ifaddr, {:local, path}},
        {:active, false},
        {:packet, :raw}
      ])

    parent = self()

    acceptor =
      spawn(fn ->
        case :gen_tcp.accept(lsock, 5_000) do
          {:ok, peer} ->
            send(parent, {:silent_accepted, peer})
            recv_until_closed(peer, parent)
            :gen_tcp.close(peer)

          _ ->
            :ok
        end
      end)

    on_exit(fn ->
      Process.exit(acceptor, :kill)
      :gen_tcp.close(lsock)
      File.rm(path)
    end)

    {:local, path}
  end

  defp received_socks(tag) do
    receive do
      {^tag, sock} -> [sock | received_socks(tag)]
    after
      0 -> []
    end
  end

  defp recv_until_closed(peer, parent) do
    case :gen_tcp.recv(peer, 0, 5_000) do
      {:ok, _data} -> recv_until_closed(peer, parent)
      {:error, reason} -> send(parent, {:silent_peer_closed, reason})
    end
  end

  describe "lifecycle and supervision" do
    test "open/2 starts an unlinked :temporary worker under Cordial.Lockdown.Supervisor", %{
      tls: tls
    } do
      dev = %{id: 1, udid: "UDID-OPEN-1", connection_type: "USB"}

      {_mock, ep} =
        start_mock(
          devices: [dev],
          pair_records: %{"UDID-OPEN-1" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts
        )

      assert {:ok, conn} = Lockdown.open("UDID-OPEN-1", endpoint: ep)
      assert is_pid(conn)

      # Unlinked from caller
      {:links, links} = Process.info(self(), :links)
      refute conn in links

      # Supervised under Cordial.Lockdown.Supervisor
      children = DynamicSupervisor.which_children(Cordial.Lockdown.Supervisor)
      assert Enum.any?(children, fn {_id, pid, _type, _mods} -> pid == conn end)

      mon = Process.monitor(conn)
      assert :ok == Lockdown.stop(conn)
      assert_receive {:DOWN, ^mon, :process, ^conn, :normal}, 5_000
      assert :ok == Lockdown.stop(conn)
      assert {:error, %Error{reason: :closed}} = Lockdown.query_type(conn)
    end

    test "open/2 respects custom supervisor: override", %{tls: tls} do
      dev = %{id: 2, udid: "UDID-SUP-2", connection_type: "USB"}

      {_mock, ep} =
        start_mock(
          devices: [dev],
          pair_records: %{"UDID-SUP-2" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts
        )

      custom_sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})

      assert {:ok, conn} = Lockdown.open("UDID-SUP-2", endpoint: ep, supervisor: custom_sup)

      assert [{:undefined, ^conn, :worker, [Cordial.Server.LockdownConn]}] =
               DynamicSupervisor.which_children(custom_sup)

      default_pids =
        Cordial.Lockdown.Supervisor
        |> DynamicSupervisor.which_children()
        |> Enum.map(&elem(&1, 1))

      refute conn in default_pids

      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(conn)
      assert :ok == Lockdown.stop(conn)
    end

    test "open/2 does not block unrelated opens under the shared supervisor when an endpoint stalls",
         %{tls: tls} do
      stalled_path = Sync.temp_socket_path("cordial_stalled")

      File.rm(stalled_path)

      {:ok, stalled_listen} =
        :gen_tcp.listen(0, [
          :binary,
          {:ifaddr, {:local, stalled_path}},
          {:active, false},
          {:packet, :raw}
        ])

      on_exit(fn ->
        :gen_tcp.close(stalled_listen)
        File.rm(stalled_path)
      end)

      parent = self()

      stalled_acceptor =
        spawn_link(fn ->
          case :gen_tcp.accept(stalled_listen, 5_000) do
            {:ok, peer} ->
              send(parent, :stalled_accepted)
              receive do: (:stop -> :gen_tcp.close(peer))

            _ ->
              :ok
          end
        end)

      dev = %{id: 4, udid: "UDID-FAST-4", connection_type: "USB"}

      {_mock, fast_ep} =
        start_mock(
          devices: [dev],
          pair_records: %{"UDID-FAST-4" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts
        )

      shared_sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})

      stalled_task =
        Task.async(fn ->
          Lockdown.open("UDID-STALLED",
            endpoint: {:local, stalled_path},
            supervisor: shared_sup,
            timeout: :infinity
          )
        end)

      assert_receive :stalled_accepted, 5_000

      assert {:ok, fast_conn} =
               Lockdown.open("UDID-FAST-4",
                 endpoint: fast_ep,
                 supervisor: shared_sup,
                 timeout: 5_000
               )

      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(fast_conn)
      assert :ok == Lockdown.stop(fast_conn)

      send(stalled_acceptor, :stop)
      assert {:error, %Error{reason: :closed}} = Task.await(stalled_task, 5_000)
      Sync.assert_no_children(shared_sup)
    end

    test "open/2 connects in the caller: a caller exiting mid-connect closes its socket and leaves no worker" do
      ep = start_silent_endpoint()
      sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})

      caller =
        spawn(fn ->
          Lockdown.open("UDID-STALLED-CALLER",
            endpoint: ep,
            supervisor: sup,
            timeout: :infinity
          )
        end)

      assert_receive {:silent_accepted, _peer}, 5_000

      # The connection is made in the caller; no worker exists until handoff.
      assert [] == DynamicSupervisor.which_children(sup)

      Process.exit(caller, :kill)

      assert_receive {:silent_peer_closed, :closed}, 5_000
      Sync.assert_no_children(sup)
    end

    test "with_session/3 caller exiting mid-connect closes its socket and leaves no worker" do
      ep = start_silent_endpoint()
      sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})

      caller =
        spawn(fn ->
          Cordial.with_session(
            "UDID-STALLED-SESSION",
            [endpoint: ep, supervisor: sup, timeout: :infinity],
            fn _conn -> :ok end
          )
        end)

      assert_receive {:silent_accepted, _peer}, 5_000

      # The connection is made in the caller; no worker exists until handoff.
      assert [] == DynamicSupervisor.which_children(sup)

      Process.exit(caller, :kill)

      assert_receive {:silent_peer_closed, :closed}, 5_000
      Sync.assert_no_children(sup)
    end

    test "open/2 caller exiting between starting the worker and attaching leaves no worker", %{
      tls: tls
    } do
      dev = %{id: 8, udid: "UDID-HANDOFF-8", connection_type: "USB"}

      {_mock, ep} =
        start_mock(
          devices: [dev],
          pair_records: %{"UDID-HANDOFF-8" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts
        )

      sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})
      parent = self()

      caller =
        spawn(fn ->
          Process.put(:handoff_observer, parent)

          Lockdown.open("UDID-HANDOFF-8",
            endpoint: ep,
            supervisor: sup,
            transport: HandoffStallTransport
          )
        end)

      assert_receive {:handoff_stalled, conn}, 5_000
      assert [{_, ^conn, _, _}] = DynamicSupervisor.which_children(sup)

      conn_mon = Process.monitor(conn)
      Process.exit(caller, :kill)

      assert_receive {:DOWN, ^conn_mon, :process, ^conn, :normal}, 5_000
      Sync.assert_no_children(sup)
    end

    test "open/2 connection stops promptly when its owner has already exited", %{
      tls: tls
    } do
      dev = %{id: 6, udid: "UDID-OWNER-6", connection_type: "USB"}

      {_mock, ep} =
        start_mock(
          devices: [dev],
          pair_records: %{"UDID-OWNER-6" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts
        )

      sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})
      {owner, owner_mon} = spawn_monitor(fn -> :ok end)
      assert_receive {:DOWN, ^owner_mon, :process, ^owner, :normal}, 5_000

      # The connection sees its owner's :DOWN at once, so it may stop before or
      # after the socket is attached.
      case Lockdown.open("UDID-OWNER-6", endpoint: ep, supervisor: sup, owner: owner) do
        {:ok, conn} ->
          conn_mon = Process.monitor(conn)
          assert_receive {:DOWN, ^conn_mon, :process, ^conn, reason}, 5_000
          assert reason in [:normal, :noproc]

        {:error, %Error{reason: :closed}} ->
          :ok
      end

      Sync.assert_no_children(sup)
    end

    test "open/2 is owned by its caller by default: the connection stops when the caller exits",
         %{tls: tls} do
      dev = %{id: 9, udid: "UDID-OWNER-9", connection_type: "USB"}

      {_mock, ep} =
        start_mock(
          devices: [dev],
          pair_records: %{"UDID-OWNER-9" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts
        )

      sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})
      parent = self()

      caller =
        spawn(fn ->
          {:ok, conn} = Lockdown.open("UDID-OWNER-9", endpoint: ep, supervisor: sup)
          send(parent, {:opened, conn})
          receive do: (:stop -> :ok)
        end)

      assert_receive {:opened, conn}, 5_000
      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(conn)

      conn_mon = Process.monitor(conn)
      send(caller, :stop)
      assert_receive {:DOWN, ^conn_mon, :process, ^conn, :normal}, 5_000
      Sync.assert_no_children(sup)
    end

    test "open/2 with owner: nil outlives its caller", %{tls: tls} do
      dev = %{id: 10, udid: "UDID-OWNER-10", connection_type: "USB"}

      {_mock, ep} =
        start_mock(
          devices: [dev],
          pair_records: %{"UDID-OWNER-10" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts
        )

      sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})
      parent = self()

      {caller, caller_mon} =
        spawn_monitor(fn ->
          {:ok, conn} = Lockdown.open("UDID-OWNER-10", endpoint: ep, supervisor: sup, owner: nil)
          send(parent, {:opened, conn})
        end)

      assert_receive {:opened, conn}, 5_000
      assert_receive {:DOWN, ^caller_mon, :process, ^caller, :normal}, 5_000

      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(conn)
      assert :ok == Lockdown.stop(conn)
    end

    test "start_link/1 connection has no owner by default", %{tls: tls} do
      dev = %{id: 11, udid: "UDID-OWNER-11", connection_type: "USB"}

      {_mock, ep} =
        start_mock(
          devices: [dev],
          pair_records: %{"UDID-OWNER-11" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts
        )

      parent = self()

      # A normal exit does not travel down the link, so only an owner monitor
      # could stop the connection here.
      {starter, starter_mon} =
        spawn_monitor(fn ->
          {:ok, conn} = Lockdown.start_link(device: "UDID-OWNER-11", endpoint: ep)
          send(parent, {:started, conn})
        end)

      assert_receive {:started, conn}, 5_000
      assert_receive {:DOWN, ^starter_mon, :process, ^starter, :normal}, 5_000

      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(conn)
      assert :ok == Lockdown.stop(conn)
    end

    test "open/2 connection stops when its owner exits after open", %{tls: tls} do
      dev = %{id: 7, udid: "UDID-OWNER-7", connection_type: "USB"}

      {_mock, ep} =
        start_mock(
          devices: [dev],
          pair_records: %{"UDID-OWNER-7" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts
        )

      owner = spawn(fn -> receive do: (:stop -> :ok) end)
      assert {:ok, conn} = Lockdown.open("UDID-OWNER-7", endpoint: ep, owner: owner)
      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(conn)

      conn_mon = Process.monitor(conn)
      send(owner, :stop)
      assert_receive {:DOWN, ^conn_mon, :process, ^conn, :normal}, 5_000
    end

    test "open/2 closes its socket and re-raises when a {:via, ...} supervisor lookup raises",
         %{tls: tls} do
      dev = %{id: 14, udid: "UDID-VIA-14", connection_type: "USB"}

      {_mock, ep} =
        start_mock(devices: [dev], pair_records: %{}, server_ssl_opts: tls.server_ssl_opts)

      Process.put(:socket_observer, self())
      missing_reg = :"cordial_missing_registry_#{System.unique_integer([:positive])}"

      assert_raise ArgumentError, ~r/unknown registry/, fn ->
        Lockdown.open("UDID-VIA-14",
          endpoint: ep,
          transport: SocketReportTransport,
          supervisor: {:via, Registry, {missing_reg, :sup}}
        )
      end

      # Every socket opened, including the lockdown socket, is closed.
      connected = received_socks(:connected)
      assert length(connected) >= 2
      assert Enum.sort(received_socks(:closed)) == Enum.sort(connected)
    end

    test "start_link/1 supports running directly under a caller's Supervisor with name:", %{
      tls: tls
    } do
      dev = %{id: 3, udid: "UDID-LINK-3", connection_type: "USB"}

      {_mock, ep} =
        start_mock(
          devices: [dev],
          pair_records: %{"UDID-LINK-3" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts
        )

      name = :"cordial_lockdown_#{System.unique_integer([:positive])}"

      _lockdown = start_supervised!({Lockdown, device: "UDID-LINK-3", endpoint: ep, name: name})

      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(name)
      assert {:ok, "Mock iPhone"} = Lockdown.get_value(name, key: "DeviceName")
    end

    test "start_link/1 reports refused endpoint and absent device synchronously without crashing a linked caller",
         %{tls: tls} do
      refused_path = Sync.temp_socket_path("cordial_refused")

      File.rm(refused_path)

      {:ok, lsock} =
        :gen_tcp.listen(0, [
          :binary,
          {:ifaddr, {:local, refused_path}},
          {:active, false},
          {:packet, :raw}
        ])

      :ok = :gen_tcp.close(lsock)
      on_exit(fn -> File.rm(refused_path) end)

      dev = %{id: 5, udid: "UDID-PRESENT-5", connection_type: "USB"}

      {_mock, ep} =
        start_mock(
          devices: [dev],
          pair_records: %{"UDID-PRESENT-5" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts
        )

      parent = self()

      {caller, mon} =
        spawn_monitor(fn ->
          refused_res =
            Lockdown.start_link(device: "UDID-REFUSED", endpoint: {:local, refused_path})

          absent_res = Lockdown.start_link(device: "UNKNOWN", endpoint: ep)
          send(parent, {:results, refused_res, absent_res, Process.alive?(self())})
        end)

      assert_receive {:results, refused_res, absent_res, true}, 5_000
      assert {:error, %Error{reason: :transport_error, detail: :econnrefused}} = refused_res
      assert {:error, %Error{reason: :device_not_found, detail: "UNKNOWN"}} = absent_res
      assert_receive {:DOWN, ^mon, :process, ^caller, :normal}, 5_000

      sup_result =
        Task.async(fn ->
          Process.flag(:trap_exit, true)

          Supervisor.start_link(
            [{Lockdown, device: "UNKNOWN", endpoint: ep}],
            strategy: :one_for_one
          )
        end)
        |> Task.await(5_000)

      assert {:error,
              {:shutdown,
               {:failed_to_start_child, Lockdown,
                %Error{reason: :device_not_found, detail: "UNKNOWN"}}}} = sup_result
    end

    test "start_link/1 reports structured :timeout error when the connection exceeds :timeout" do
      stalled_path = Sync.temp_socket_path("cordial_start_link_stalled")

      File.rm(stalled_path)

      {:ok, stalled_listen} =
        :gen_tcp.listen(0, [
          :binary,
          {:ifaddr, {:local, stalled_path}},
          {:active, false},
          {:packet, :raw}
        ])

      on_exit(fn ->
        :gen_tcp.close(stalled_listen)
        File.rm(stalled_path)
      end)

      stalled_acceptor =
        spawn_link(fn ->
          case :gen_tcp.accept(stalled_listen, 5_000) do
            {:ok, peer} ->
              receive do: (:stop -> :gen_tcp.close(peer))

            _ ->
              :ok
          end
        end)

      parent = self()

      {caller, mon} =
        spawn_monitor(fn ->
          stalled_socket_res =
            Lockdown.start_link(
              device: "UDID-STALLED",
              endpoint: {:local, stalled_path},
              timeout: 50
            )

          send(parent, {:timeout_results, stalled_socket_res})
        end)

      assert_receive {:timeout_results, stalled_socket_res}, 5_000
      assert {:error, %Error{reason: :timeout}} = stalled_socket_res
      assert_receive {:DOWN, ^mon, :process, ^caller, :normal}, 5_000

      send(stalled_acceptor, :stop)
    end
  end

  describe "protocol operations" do
    test "full authenticated TLS lockdown lifecycle: QueryType, GetValue, StartSession, StartService, StopSession",
         %{tls: tls} do
      dev = %{id: 10, udid: "UDID-FULL-10", connection_type: "USB"}

      {mock, ep} =
        start_mock(
          devices: [dev],
          pair_records: %{"UDID-FULL-10" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.mobile.diagnostics_relay" => %{
                port: 51_234,
                ssl?: true,
                handler: fn _mode, _sock -> :ok end
              }
            }
          }
        )

      {:ok, conn} = Lockdown.open("UDID-FULL-10", endpoint: ep)
      on_exit(fn -> Lockdown.stop(conn) end)

      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(conn)

      assert {:ok, %{"DeviceName" => "Mock iPhone", "ProductVersion" => "18.2"}} =
               Lockdown.get_value(conn)

      assert {:ok, "Mock iPhone"} = Lockdown.get_value(conn, key: "DeviceName")

      assert {:ok, 128_000_000_000} =
               Lockdown.get_value(conn, domain: "com.apple.disk_usage", key: "TotalDiskCapacity")

      # StartService before StartSession must fail with :not_authenticated without hitting wire
      assert {:error, %Error{reason: :not_authenticated}} =
               Lockdown.start_service(conn, "com.apple.mobile.diagnostics_relay")

      refute Enum.any?(MockUsbmuxd.events(mock), &match?({:lockdown, "StartService", _, _}, &1))

      # StartSession auto-fetches pair record from usbmuxd and upgrades to TLS
      assert {:ok, :connected} == Lockdown.phase(conn)
      assert :ok == Lockdown.start_session(conn)
      assert {:ok, :session_active} == Lockdown.phase(conn)

      # Subsequent calls execute over TLS
      assert {:ok, %{port: 51_234, ssl?: true}} ==
               Lockdown.start_service(conn, "com.apple.mobile.diagnostics_relay")

      assert {:error, %Error{reason: :lockdown_error, detail: "InvalidService"}} ==
               Lockdown.start_service(conn, "com.apple.does.not.exist")

      # StopSession sends the active SessionID and closes TLS connection
      assert :ok == Lockdown.stop_session(conn)
      assert {:ok, :closed} == Lockdown.phase(conn)
      assert {:error, %Error{reason: :closed}} = Lockdown.query_type(conn)

      events = MockUsbmuxd.events(mock)
      assert {:read_pair_record, "UDID-FULL-10"} in events
      assert :lockdown_tls_upgraded in events
      assert Enum.any?(events, &match?({:lockdown, "StartService", true, _}, &1))
      assert {:stop_session, "MOCK-SESSION-001"} in events
    end

    test "start_session works with explicit %PairRecord{} struct and with EnableSessionSSL: false",
         %{tls: tls} do
      dev = %Device{id: 11, udid: "UDID-STRUCT-11", connection_type: :usb}

      {mock, ep} =
        start_mock(
          devices: [%{id: 11, udid: "UDID-STRUCT-11", connection_type: "USB"}],
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{enable_session_ssl?: false}
        )

      # Passing %Device{} skips ListDevices; passing %PairRecord{} skips ReadPairRecord
      {:ok, conn} = Lockdown.open(dev, endpoint: ep, pair_record: tls.pair_record)
      on_exit(fn -> Lockdown.stop(conn) end)

      assert :ok == Lockdown.start_session(conn)
      assert {:ok, :session_active} == Lockdown.phase(conn)
      assert :ok == Lockdown.stop_session(conn)
      # Non-TLS StopSession returns to :connected phase so QueryType still works
      assert {:ok, :connected} == Lockdown.phase(conn)
      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(conn)

      events = MockUsbmuxd.events(mock)
      refute :list_devices in events
      refute Enum.any?(events, &match?({:read_pair_record, _}, &1))
    end

    test "pair, validate_pair, and unpair strip private keys from wire requests and surface lockdown errors",
         %{tls: tls} do
      dev = %{id: 12, udid: "UDID-PAIR-12", connection_type: "USB"}

      stored_with_secrets =
        tls.pair_record_map
        |> Map.put("RootPrivateKey", Pealist.Data.new("secret-root-key"))
        |> Map.put("EscrowBag", Pealist.Data.new("secret-escrow-bag"))

      {mock, ep} =
        start_mock(
          devices: [dev],
          pair_records: %{"UDID-PAIR-12" => stored_with_secrets},
          server_ssl_opts: tls.server_ssl_opts
        )

      {:ok, conn} = Lockdown.open("UDID-PAIR-12", endpoint: ep)
      on_exit(fn -> Lockdown.stop(conn) end)

      assert {:ok, %{"Request" => "Pair", "EscrowBag" => _}} =
               Lockdown.pair(conn, pair_record: stored_with_secrets)

      assert :ok == Lockdown.validate_pair(conn)
      assert :ok == Lockdown.unpair(conn)

      wire_pair_requests =
        mock
        |> MockUsbmuxd.events()
        |> Enum.filter(
          &match?({:lockdown, req, _, _} when req in ["Pair", "ValidatePair", "Unpair"], &1)
        )

      assert length(wire_pair_requests) == 3

      for {:lockdown, _req, _tls?, msg} <- wire_pair_requests do
        pr = Map.fetch!(msg, "PairRecord")
        refute Map.has_key?(pr, "HostPrivateKey")
        refute Map.has_key?(pr, "RootPrivateKey")
        refute Map.has_key?(pr, "EscrowBag")
        assert pr["HostID"] == "MOCK-HOST-ID-1234"
        assert pr["SystemBUID"] == "MOCK-SYSTEM-BUID-5678"
        assert Map.has_key?(pr, "HostCertificate")
        assert Map.has_key?(pr, "RootCertificate")
      end

      # Error response from lockdownd
      {_err_mock, err_ep} =
        start_mock(
          devices: [dev],
          pair_records: %{"UDID-PAIR-12" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{pair_error: "PasswordProtected", validate_pair_error: "InvalidHostID"}
        )

      {:ok, err_conn} = Lockdown.open("UDID-PAIR-12", endpoint: err_ep)
      on_exit(fn -> Lockdown.stop(err_conn) end)

      assert {:error, %Error{reason: :lockdown_error, detail: "PasswordProtected"}} =
               Lockdown.pair(err_conn, pair_record: stored_with_secrets)

      assert {:error, %Error{reason: :lockdown_error, detail: "InvalidHostID"}} =
               Lockdown.validate_pair(err_conn)
    end

    test "returns structured errors for missing device, missing pair record, untrusted TLS, and bad supervisor",
         %{tls: tls} do
      dev = %{id: 13, udid: "UDID-ERR-13", connection_type: "USB"}

      {_mock, ep} =
        start_mock(
          devices: [dev],
          pair_records: %{},
          server_ssl_opts: tls.untrusted_server_ssl_opts
        )

      assert {:error, %Error{reason: :device_not_found, detail: "UNKNOWN"}} =
               Lockdown.open("UNKNOWN", endpoint: ep)

      assert {:error, %Error{reason: :supervisor_not_found, detail: :no_such_sup}} =
               Lockdown.open("UDID-ERR-13", endpoint: ep, supervisor: :no_such_sup)

      {:ok, conn} = Lockdown.open("UDID-ERR-13", endpoint: ep)
      on_exit(fn -> Lockdown.stop(conn) end)

      # Missing pair record on usbmuxd
      assert {:error, %Error{reason: :pair_record_not_found, detail: "UDID-ERR-13"}} =
               Lockdown.start_session(conn)

      # Untrusted server cert causes TLS failure
      capture_log(fn ->
        assert {:error, %Error{reason: :tls_failed}} =
                 Lockdown.start_session(conn, pair_record: tls.pair_record)
      end)

      # Unavailable remote node returns structured :closed error instead of exiting
      assert {:error, %Error{reason: :closed}} =
               Lockdown.query_type({:remote_lockdown, :"offline@127.0.0.1"})

      assert :ok == Lockdown.stop({:remote_lockdown, :"offline@127.0.0.1"})
    end
  end
end
