defmodule Cordial.LockdownTest do
  use ExUnit.Case, async: true

  import ExUnit.CaptureLog

  alias Cordial.{Device, Error, Lockdown}
  alias Cordial.Server.LockdownConn
  alias Cordial.Test.{MockUsbmuxd, Sync}
  alias Cordial.Transport.Socket
  alias Cordial.Wire.MuxFrame

  defmodule GateTransport do
    @behaviour Cordial.Transport

    @impl true
    def connect({ep, parent, stage}, timeout) do
      Process.put(__MODULE__, {parent, stage})
      Socket.connect(ep, timeout)
    end

    @impl true
    def send(sock, payload, timeout) do
      case Process.get(__MODULE__) do
        {parent, :write} ->
          Kernel.send(parent, {:write, self(), sock})
          Process.sleep(:infinity)

        _ ->
          Socket.send(sock, payload, timeout)
      end
    end

    @impl true
    def setopts(sock, opts) do
      case Process.get(__MODULE__) do
        {parent, :activation} ->
          Kernel.send(parent, {:activation, self(), sock})

          receive do
            :release -> Socket.setopts(sock, opts)
            :fail -> {:error, :eio}
          end

        _ ->
          Socket.setopts(sock, opts)
      end
    end

    @impl true
    def controlling_process(_, _), do: flunk("unexpected ownership transfer")
    @impl true
    defdelegate recv(sock, length, timeout), to: Socket
    @impl true
    defdelegate upgrade_tls(sock, creds, timeout), to: Socket
    @impl true
    defdelegate handle_msg(msg, sock), to: Socket
    @impl true
    defdelegate close(sock), to: Socket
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

  defp recv_until_closed(peer, parent) do
    case :gen_tcp.recv(peer, 0, 5_000) do
      {:ok, _data} -> recv_until_closed(peer, parent)
      {:error, reason} -> send(parent, {:silent_peer_closed, reason})
    end
  end

  describe "with_connection/2 and /3" do
    setup do
      {mock, ep} =
        start_mock(
          devices: [%{id: 8, udid: "aa"}],
          lockdown: %{enable_session_ssl?: false, notify_close: self()}
        )

      {:ok, device} = Cordial.device("aa", endpoint: ep)
      %{mock: mock, ep: ep, device: device}
    end

    test "queries a discovered device and pairs by UDID without automatic authentication",
         %{mock: mock, ep: ep, device: device, tls: tls} do
      {first, result} =
        Lockdown.with_connection(device, fn conn ->
          assert {:ok, :connected} = Lockdown.phase(conn)
          {conn, Lockdown.query_type(conn)}
        end)

      assert {:ok, "com.apple.mobile.lockdown"} = result
      refute Process.alive?(first)

      opts = [endpoint: ep, pair_record: tls.pair_record_map]

      assert {:ok, %{"Request" => "Pair"}} =
               Lockdown.with_connection("aa", opts, fn conn ->
                 assert {:ok, :connected} = Lockdown.phase(conn)
                 Lockdown.pair(conn)
               end)

      events = MockUsbmuxd.events(mock)
      refute {:read_pair_record, "aa"} in events
      assert ["QueryType", "Pair"] == for({:lockdown, req, _, _} <- events, do: req)
    end

    test "preserves raises, throws and exits after stopping the worker", %{device: device} do
      run = fn fun ->
        Lockdown.with_connection(device, fn conn ->
          send(self(), {:worker, conn})
          fun.()
        end)
      end

      assert_raise RuntimeError, "failed", fn -> run.(fn -> raise "failed" end) end
      assert catch_throw(run.(fn -> throw(:cancelled) end)) == :cancelled
      assert catch_exit(run.(fn -> exit(:aborted) end)) == :aborted

      for _ <- 1..3 do
        assert_received {:worker, conn}
        refute Process.alive?(conn)
      end
    end

    test "closes a manually started session without sending StopSession",
         %{device: device, mock: mock, tls: tls} do
      conn =
        Lockdown.with_connection(device, fn conn ->
          assert :ok = Lockdown.start_session(conn, pair_record: tls.pair_record)
          conn
        end)

      refute Process.alive?(conn)
      assert_receive :lockdown_closed, 5_000
      refute Enum.any?(MockUsbmuxd.events(mock), &match?({:lockdown, "StopSession", _, _}, &1))
    end

    test "an explicit stop inside the callback is safe", %{device: device} do
      assert {:done, conn} =
               Lockdown.with_connection(device, fn conn ->
                 assert :ok = Lockdown.stop(conn)
                 {:done, conn}
               end)

      refute Process.alive?(conn)
      assert_receive :lockdown_closed, 5_000
    end

    test "caller death during the callback releases the worker and socket", %{device: device} do
      parent = self()

      caller =
        spawn(fn ->
          Lockdown.with_connection(device, fn conn ->
            send(parent, {:connected, conn})
            Process.sleep(:infinity)
          end)
        end)

      on_exit(fn -> Process.exit(caller, :kill) end)
      assert_receive {:connected, conn}, 5_000
      ref = Process.monitor(conn)
      Process.exit(caller, :kill)
      assert_receive {:DOWN, ^ref, :process, ^conn, _}, 5_000
      assert_receive :lockdown_closed, 5_000
    end

    test "failed activation skips the callback and releases the worker and socket", %{ep: ep} do
      opts = [endpoint: {ep, self(), :activation}, transport: GateTransport]

      caller =
        Task.async(fn ->
          Lockdown.with_connection(%Device{id: 8}, opts, fn _ -> flunk("unexpected callback") end)
        end)

      assert_receive {:activation, worker, sock}, 5_000
      send(worker, :fail)
      assert {:error, %Error{reason: :transport_error, detail: :eio}} = Task.await(caller)
      refute Process.alive?(worker)
      assert {:error, _} = :inet.sockname(sock.socket)
    end
  end

  describe "lifecycle and supervision" do
    test "open/2 starts an unlinked :temporary worker under Cordial.WorkerSupervisor", %{tls: tls} do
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

      # Supervised under Cordial.WorkerSupervisor
      children = DynamicSupervisor.which_children(Cordial.WorkerSupervisor)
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

      assert [{:undefined, ^conn, :worker, [Lockdown]}] =
               DynamicSupervisor.which_children(custom_sup)

      default_pids =
        Cordial.WorkerSupervisor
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

    test "opener death releases a silent worker and socket with infinite timeout" do
      ep = start_silent_endpoint()
      sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})
      name = :"silent_#{System.unique_integer([:positive])}"

      caller =
        spawn(fn ->
          Lockdown.open("UDID-STALLED-CALLER",
            endpoint: ep,
            name: name,
            supervisor: sup,
            timeout: :infinity
          )
        end)

      assert_receive {:silent_accepted, _peer}, 5_000
      worker = Process.whereis(name)
      mon = Process.monitor(worker)
      Process.exit(caller, :kill)
      assert_receive {:DOWN, ^mon, :process, ^worker, _}, 5_000
      assert_receive {:silent_peer_closed, :closed}, 5_000
      refute Process.whereis(name)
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

      assert [{_, _, _, _}] = DynamicSupervisor.which_children(sup)

      Process.exit(caller, :kill)

      assert_receive {:silent_peer_closed, :closed}, 5_000
      Sync.assert_no_children(sup)
    end

    test "an oversized Unix endpoint raises on both startup paths" do
      ep = {:local, "/" <> String.duplicate("x", 512)}

      assert_raise ArgumentError, ~r/invalid endpoint/, fn ->
        Lockdown.open("aa", endpoint: ep)
      end

      assert_raise ArgumentError, ~r/invalid endpoint/, fn ->
        Lockdown.start_link(device: "aa", endpoint: ep)
      end
    end

    test "hostnames use the normal TCP connector after startup" do
      assert :deferred = Socket.async_connect({:tcp, "localhost", 1234}, 500)
    end

    test "a TCP hostname works for both discovery and tunnel setup" do
      {_mock, {:tcp, _, port}} = start_mock(listen: :tcp, devices: [%{id: 7, udid: "aa"}])
      assert {:ok, pid} = Lockdown.open("aa", endpoint: {:tcp, "localhost", port})
      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(pid)
      assert :ok = Lockdown.stop(pid)
    end

    test "a fragmented Connect reply waits for the entire frame before switching protocols" do
      {:ok, listener} = :gen_tcp.listen(0, [:binary, ip: {127, 0, 0, 1}, active: false])
      {:ok, port} = :inet.port(listener)
      ep = {:tcp, {127, 0, 0, 1}, port}
      {:ok, worker} = Lockdown.start_link(device: %Device{id: 7}, endpoint: ep)
      opener = Task.async(fn -> Lockdown.await_ready(worker) end)
      {:ok, peer} = :gen_tcp.accept(listener, 5_000)
      assert {:ok, _request} = :gen_tcp.recv(peer, 0, 5_000)

      {:ok, <<prefix::binary-size(8), rest::binary>>} =
        MuxFrame.encode_plist(1, %{"MessageType" => "Result", "Number" => 0})

      :ok = :gen_tcp.send(peer, prefix)
      assert Task.yield(opener, 30) == nil
      :ok = :gen_tcp.send(peer, rest)
      assert :ok = Task.await(opener)
      assert {:ok, :connected} = Lockdown.phase(worker)
      :ok = Lockdown.stop(worker)
      assert {:error, :closed} = :gen_tcp.recv(peer, 0, 5_000)
      :gen_tcp.close(listener)
    end

    test "activation errors are synchronous and release the worker's own socket" do
      {_mock, ep} = start_mock(devices: [%{id: 8, udid: "aa"}])
      parent = self()

      caller =
        Task.async(fn ->
          Lockdown.open(%Device{id: 8},
            endpoint: {ep, parent, :activation},
            transport: GateTransport
          )
        end)

      assert_receive {:activation, worker, sock}, 5_000
      assert {:connected, ^worker} = Port.info(sock.socket, :connected)
      send(worker, :fail)
      assert {:error, %Error{reason: :transport_error, detail: :eio}} = Task.await(caller)
      refute Process.alive?(worker)
      assert {:error, _} = :inet.sockname(sock.socket)
    end

    test "the opener is still monitored when the transport finishes activation" do
      {_mock, ep} = start_mock(devices: [%{id: 8, udid: "aa"}])
      parent = self()

      caller =
        spawn(fn ->
          Lockdown.open(%Device{id: 8},
            endpoint: {ep, parent, :activation},
            transport: GateTransport,
            timeout: :infinity
          )
        end)

      assert_receive {:activation, worker, sock}, 5_000
      mon = Process.monitor(worker)
      caller_ref = Process.monitor(caller)
      Process.exit(caller, :kill)
      assert_receive {:DOWN, ^caller_ref, :process, _, _}
      send(worker, :release)
      assert_receive {:DOWN, ^mon, :process, ^worker, :normal}, 5_000
      assert {:error, _} = :inet.sockname(sock.socket)
    end

    test "an owner that has already exited prevents open" do
      {owner, ref} = spawn_monitor(fn -> :ok end)
      assert_receive {:DOWN, ^ref, :process, ^owner, :normal}
      ep = start_silent_endpoint()

      assert {:error, %Error{reason: :closed}} =
               Lockdown.open("UDID", endpoint: ep, owner: owner, timeout: :infinity)
    end

    test "owner death stops a worker blocked in an infinite protocol write" do
      {_mock, ep} = start_mock(devices: [%{id: 7, udid: "aa"}])
      owner = spawn(fn -> Process.sleep(:infinity) end)
      parent = self()

      {:ok, pid} =
        Lockdown.open(%Device{id: 7},
          transport: GateTransport,
          endpoint: {ep, parent, :pass},
          owner: owner
        )

      ref = Process.monitor(pid)

      :sys.replace_state(pid, fn state ->
        Process.put(GateTransport, {parent, :write})
        state
      end)

      spawn(fn -> Lockdown.query_type(pid, timeout: :infinity) end)
      assert_receive {:write, ^pid, sock}, 5_000
      Process.exit(owner, :kill)
      assert_receive {:DOWN, ^ref, :process, ^pid, :killed}, 5_000
      assert {:error, _} = :inet.sockname(sock.socket)
    end

    test "finite opens leave no EXIT messages for callers trapping exits" do
      {_mock, ep} = start_mock(devices: [%{id: 7, udid: "aa"}])
      Process.flag(:trap_exit, true)
      assert {:ok, pid} = Lockdown.open(%Device{id: 7}, endpoint: ep)
      assert :ok = Lockdown.stop(pid)
      assert {:error, %Error{reason: :device_not_found}} = Lockdown.open("UNKNOWN", endpoint: ep)
      refute_receive {:EXIT, _, _}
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

    test "a failing supervisor lookup raises before setup" do
      missing_reg = :"cordial_missing_registry_#{System.unique_integer([:positive])}"

      assert_raise ArgumentError, ~r/unknown registry/, fn ->
        Lockdown.open("UDID-VIA", supervisor: {:via, Registry, {missing_reg, :sup}})
      end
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

      spec =
        Supervisor.child_spec({Lockdown, device: "UDID-LINK-3", endpoint: ep, name: name},
          restart: :permanent
        )

      pid = start_supervised!(spec)
      assert :ok = Lockdown.await_ready(name)
      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(name)

      Process.exit(pid, :kill)
      Sync.wait_until(fn -> is_pid(Process.whereis(name)) and Process.whereis(name) != pid end)
      assert :ok = Lockdown.await_ready(name)
      assert {:ok, "Mock iPhone"} = Lockdown.get_value(name, key: "DeviceName")
    end

    test "open reports absent devices and refused sockets synchronously" do
      {_mock, ep} = start_mock(devices: [%{id: 5, udid: "bb"}])

      assert {:error, %Error{reason: :device_not_found, detail: "UNKNOWN"}} =
               Lockdown.open("UNKNOWN", endpoint: ep)

      path = Sync.temp_socket_path("cordial_refused")
      {:ok, listener} = :gen_tcp.listen(0, [:binary, ifaddr: {:local, path}, active: false])
      on_exit(fn -> File.rm(path) end)
      :ok = :gen_tcp.close(listener)

      assert {:error, %Error{reason: :transport_error, detail: :econnrefused}} =
               Lockdown.open("UDID", endpoint: {:local, path})
    end

    test "linked startup returns before the synchronous usbmuxd exchange" do
      ep = start_silent_endpoint()
      {:ok, pid} = Lockdown.start_link(device: "UDID", endpoint: ep, timeout: 500)
      assert pid in elem(Process.info(self(), :links), 1)
      mon = Process.monitor(pid)
      assert_receive {:silent_accepted, _}, 5_000
      assert_receive {:DOWN, ^mon, :process, ^pid, :normal}, 5_000
      assert_receive {:silent_peer_closed, :closed}, 5_000
      assert {:error, %Error{reason: :closed}} = Lockdown.await_ready(pid)
    end

    test "an expired start queued behind the supervisor never contacts the daemon" do
      sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})
      ep = start_silent_endpoint()
      :sys.suspend(sup)

      task =
        Task.async(fn -> Lockdown.open("UDID", endpoint: ep, supervisor: sup, timeout: 50) end)

      try do
        Sync.wait_until(fn -> elem(Process.info(sup, :message_queue_len), 1) > 0 end)
        Process.sleep(75)
      after
        :sys.resume(sup)
      end

      assert {:error, %Error{reason: :timeout}} = Task.await(task)
      assert [] == DynamicSupervisor.which_children(sup)
      refute_received {:silent_accepted, _}
    end
  end

  defp record_call(parent, {:in, {:"$gen_call", _, request}}, _) do
    case request do
      :phase -> send(parent, :phase_call)
      {:request, _, _} -> send(parent, :protocol_call)
      _ -> send(parent, :other_call)
    end

    parent
  end

  defp record_call(parent, _, _), do: parent

  describe "protocol operations" do
    test "worker status omits setup credentials, request arguments and debug logs" do
      status = %{
        state: %{cfg: %{pair_record: :private_marker}},
        message: {:request, :private_marker},
        reason: {:error, [:private_marker]},
        log: [:private_marker]
      }

      assert Lockdown.format_status(status) == %{
               state: %{phase: :connecting},
               message: :redacted,
               reason: :redacted,
               log: []
             }
    end

    test "rejected authentication and metadata replacement preserve the startup record" do
      dev = %{id: 15, udid: "UDID-REJECTED", connection_type: "USB"}
      {_, ep} = start_mock(devices: [dev], lockdown: %{start_session_error: "InvalidHostID"})
      initial = %{"HostID" => "initial"}
      {:ok, conn} = Lockdown.open(dev.udid, endpoint: ep, pair_record: initial)
      on_exit(fn -> Lockdown.stop(conn) end)

      assert {:error, %Error{reason: :invalid_request}} =
               LockdownConn.put_meta(conn, %{})

      rejected = %{"HostID" => "other", "SystemBUID" => "other"}

      assert {:error, %Error{reason: :lockdown_error, detail: "InvalidHostID"}} =
               Lockdown.start_session(conn, pair_record: rejected)

      assert {:error,
              %Error{reason: :invalid_pair_record, detail: {:missing_field, "SystemBUID"}}} =
               Lockdown.start_session(conn)
    end

    test "routine calls normalize timeouts and closed references by name and PID" do
      name = __MODULE__.RoutineCalls
      dev = %{id: 14, udid: "UDID-ROUTINE", connection_type: "USB"}
      {_, ep} = start_mock(devices: [dev])
      {:ok, conn} = Lockdown.open(dev.udid, endpoint: ep, name: name)
      on_exit(fn -> Lockdown.stop(conn) end)

      assert {:ok, "Mock iPhone"} = Lockdown.get_value(name, key: "DeviceName")
      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(name)

      :ok = :sys.suspend(conn)

      try do
        assert {:error, %Error{reason: :timeout}} = Lockdown.query_type(name, timeout: 5)
        assert {:error, %Error{reason: :timeout}} = Lockdown.get_value(conn, timeout: 5)
      after
        :ok = :sys.resume(conn)
      end

      :ok = Lockdown.stop(conn)

      for server <- [name, conn] do
        assert {:error, %Error{reason: :closed}} = Lockdown.query_type(server)
        assert {:error, %Error{reason: :closed}} = Lockdown.get_value(server)
        assert {:error, %Error{reason: :closed}} = Lockdown.stop_session(server)
      end
    end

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

      # Observe calls without capturing arguments, replies or credentials.
      :ok = :sys.install(conn, {&record_call/3, self()})
      assert {:ok, :session_active} = Lockdown.phase(conn)
      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(conn)
      assert {:ok, "Mock iPhone"} = Lockdown.get_value(conn, key: "DeviceName")

      # Subsequent calls execute over TLS
      assert {:ok, %{port: 51_234, ssl?: true}} ==
               Lockdown.start_service(conn, "com.apple.mobile.diagnostics_relay")

      assert {:error, %Error{reason: :lockdown_error, detail: "InvalidService"}} ==
               Lockdown.start_service(conn, "com.apple.does.not.exist")

      # StopSession sends the active SessionID and closes TLS connection
      assert :ok == Lockdown.stop_session(conn)
      assert_received :phase_call
      for _ <- 1..5, do: assert_received(:protocol_call)
      refute_received :phase_call
      refute_received :protocol_call
      refute_received :other_call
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

      # An explicit record replaces the startup record after authentication.
      initial = %{"HostPrivateKey" => "private-marker"}
      {:ok, conn} = Lockdown.open(dev, endpoint: ep, pair_record: initial)
      on_exit(fn -> Lockdown.stop(conn) end)

      status = :sys.get_status(conn) |> inspect(limit: :infinity)
      refute status =~ "private-marker"
      refute inspect(:sys.get_state(conn)) =~ "private-marker"

      assert :ok == Lockdown.start_session(conn, pair_record: tls.pair_record)
      assert {:ok, :session_active} == Lockdown.phase(conn)
      assert :ok == Lockdown.stop_session(conn)
      # A plaintext session can authenticate again using the updated cache.
      assert {:ok, :connected} == Lockdown.phase(conn)
      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(conn)
      assert :ok == Lockdown.start_session(conn)
      assert :ok == Lockdown.stop_session(conn)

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

      {:ok, conn} = Lockdown.open("UDID-PAIR-12", endpoint: ep, pair_record: stored_with_secrets)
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
      refute {:read_pair_record, "UDID-PAIR-12"} in MockUsbmuxd.events(mock)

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
      {err_mock, err_ep} =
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

      MockUsbmuxd.clear_events(err_mock)
      assert :ok == Lockdown.unpair(err_conn)
      assert {:read_pair_record, "UDID-PAIR-12"} in MockUsbmuxd.events(err_mock)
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

      # Even an unreachable remote name is rejected without attempting a call.
      assert {:error, %Error{reason: :invalid_target}} =
               Lockdown.query_type({:remote_lockdown, :"offline@127.0.0.1"})

      assert {:error, %Error{reason: :invalid_target}} =
               Lockdown.stop({:remote_lockdown, :"offline@127.0.0.1"})
    end
  end
end
