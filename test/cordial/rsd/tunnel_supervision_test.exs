defmodule Cordial.RSD.TunnelSupervisionTest do
  # Mutates Cordial's application supervision tree (stopping and restarting
  # Cordial.RSD.Supervisor / :cordial / :smolnet), so this suite runs synchronously.
  use ExUnit.Case, async: false

  @compile {:no_warn_undefined, [SmolNet]}

  alias Cordial.Transport.SmolNet, as: SmolNetTransport

  test "Cordial.Supervisor preserves Syslog.Supervisor and includes internal RSD.Supervisor" do
    child_ids =
      Cordial.Supervisor
      |> Supervisor.which_children()
      |> Enum.map(&elem(&1, 0))

    assert Cordial.Syslog.Supervisor in child_ids
    assert Cordial.RSD.Supervisor in child_ids
  end

  if SmolNetTransport.available?() do
    alias Cordial.{Channel, Device, Error, Lockdown}
    alias Cordial.RSD.Tunnel
    alias Cordial.Test.{MockCoreDeviceProxy, MockUsbmuxd, Sync}

    setup_all do
      {:ok, tls: MockUsbmuxd.tls_materials()}
    end

    defp start_proxy_mock(tls, udid, notify) do
      {:ok, mock} =
        MockUsbmuxd.start_link(
          devices: [%{id: 1, udid: udid, connection_type: "USB", product_id: 4776}],
          pair_records: %{udid => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              Tunnel.service_name() => %{
                port: 55_901,
                ssl?: true,
                handler: MockCoreDeviceProxy.handler(notify: notify)
              }
            }
          }
        )

      on_exit(fn -> MockUsbmuxd.stop(mock) end)
      {mock, MockUsbmuxd.endpoint(mock)}
    end

    test "closes proxy channel and exits with redacted :noproc when Cordial.RSD.Supervisor is stopped",
         %{tls: tls} do
      udid = "00008120-RSD-NOPROC"
      {_mock, ep} = start_proxy_mock(tls, udid, self())

      {:ok, conn} = Lockdown.connect(udid, endpoint: ep)
      {:ok, session} = Lockdown.start_session(conn)
      on_exit(fn -> Lockdown.close(session) end)

      on_exit(fn ->
        case Supervisor.restart_child(Cordial.Supervisor, Cordial.RSD.Supervisor) do
          {:ok, pid} when is_pid(pid) -> :ok
          {:error, :running} -> :ok
        end
      end)

      assert :ok == Supervisor.terminate_child(Cordial.Supervisor, Cordial.RSD.Supervisor)
      assert Process.whereis(Cordial.RSD.Supervisor) == nil

      reason = catch_exit(Tunnel.open(session, timeout: 5_000))

      assert {:noproc, {DynamicSupervisor, :start_child, [Cordial.RSD.Supervisor, :redacted]}} =
               reason

      # Proxy channel opened during setup was closed cleanly on :noproc
      assert_receive {:proxy_closed, _}, 2_000
    end

    test "stopping Cordial.RSD.Supervisor tears down running tunnels, stacks, feeders, and proxy channels",
         %{tls: tls} do
      udid = "00008120-RSD-SUP-SHUTDOWN"
      {_mock, ep} = start_proxy_mock(tls, udid, self())

      on_exit(fn ->
        case Supervisor.restart_child(Cordial.Supervisor, Cordial.RSD.Supervisor) do
          {:ok, pid} when is_pid(pid) -> :ok
          {:error, :running} -> :ok
        end
      end)

      assert {:ok, %Tunnel{} = tunnel} = Tunnel.open(udid, endpoint: ep, timeout: 10_000)
      %{ingress_pid: feeder_pid} = :sys.get_state(tunnel.pid)

      assert {:ok, ch} = Tunnel.connect(tunnel, tunnel.rsd_port, 5_000)
      assert :ok == Channel.send(ch, "hi", 5_000)
      assert {:ok, "hi"} == Channel.recv(ch, 2, 5_000)
      :ok = Channel.close(ch)

      worker_mon = Sync.monitor_registered(tunnel.pid)
      feeder_mon = Process.monitor(feeder_pid)
      stack_mon = SmolNet.monitor(tunnel.stack)

      assert :ok == Supervisor.terminate_child(Cordial.Supervisor, Cordial.RSD.Supervisor)

      assert_receive {:DOWN, ^worker_mon, :process, _, :shutdown}, 2_000
      assert_receive {:DOWN, ^feeder_mon, :process, ^feeder_pid, _}, 2_000
      assert_receive {:DOWN, ^stack_mon, :process, _, _}, 2_000
      assert_receive {:proxy_closed, _}, 2_000
    end

    test "Application.stop(:cordial) tears down running tunnels cleanly", %{tls: tls} do
      udid = "00008120-RSD-APP-STOP"
      {_mock, ep} = start_proxy_mock(tls, udid, self())

      on_exit(fn ->
        {:ok, _} = Application.ensure_all_started(:cordial)
      end)

      assert {:ok, %Tunnel{} = tunnel} = Tunnel.open(udid, endpoint: ep, timeout: 10_000)
      assert_receive {:proxy_started, _, _}, 2_000
      %{ingress_pid: feeder_pid} = :sys.get_state(tunnel.pid)

      worker_mon = Sync.monitor_registered(tunnel.pid)
      feeder_mon = Process.monitor(feeder_pid)
      stack_mon = SmolNet.monitor(tunnel.stack)

      assert :ok == Application.stop(:cordial)

      assert_receive {:DOWN, ^worker_mon, :process, _, :shutdown}, 2_000
      assert_receive {:DOWN, ^feeder_mon, :process, ^feeder_pid, _}, 2_000
      assert_receive {:DOWN, ^stack_mon, :process, _, _}, 2_000
      assert_receive {:proxy_closed, _}, 2_000
    end

    test "stopping :smolnet reports :smolnet_not_started and tears down live tunnels cleanly", %{
      tls: tls
    } do
      udid = "00008120-SMOLNET-STOP"
      {_mock, ep} = start_proxy_mock(tls, udid, self())

      on_exit(fn ->
        {:ok, _} = Application.ensure_all_started(:smolnet)
      end)

      assert {:ok, %Tunnel{} = tunnel} = Tunnel.open(udid, endpoint: ep, timeout: 10_000)
      assert_receive {:proxy_started, _, _}, 2_000
      %{ingress_pid: feeder_pid} = :sys.get_state(tunnel.pid)
      worker_mon = Sync.monitor_registered(tunnel.pid)
      feeder_mon = Process.monitor(feeder_pid)

      # Stop :smolnet while the tunnel is live: worker must exit cleanly without crashing in
      # terminate/2 and must still close the proxy channel.
      assert :ok == Application.stop(:smolnet)

      assert_receive {:DOWN, ^worker_mon, :process, _, :normal}, 2_000
      assert_receive {:DOWN, ^feeder_mon, :process, ^feeder_pid, _}, 2_000
      assert_receive {:proxy_closed, _}, 2_000

      # With :smolnet stopped, both SmolNetTransport.connect/2 and Tunnel.open/2 return
      # :smolnet_not_started, while invalid endpoints still raise ArgumentError first.
      assert {:error, %Error{reason: :transport_error, detail: :smolnet_not_started}} =
               SmolNetTransport.connect(
                 {:smolnet, tunnel.stack, {0, 0, 0, 0, 0, 0, 0, 1}, 80},
                 1_000
               )

      dev = %Device{id: 1, udid: udid, connection_type: :usb}
      assert_raise ArgumentError, fn -> Tunnel.open(dev, endpoint: :bad_endpoint) end
      assert_raise ArgumentError, fn -> Tunnel.open(udid, endpoint: :bad_endpoint) end

      assert {:error, %Error{reason: :tunnel_error, detail: :smolnet_not_started}} =
               Tunnel.open(dev, endpoint: ep)

      assert {:error, %Error{reason: :tunnel_error, detail: :smolnet_not_started}} =
               Tunnel.open(udid, endpoint: ep)
    end
  end
end
