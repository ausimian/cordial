defmodule Cordial.ReadmeExamplesTest do
  use ExUnit.Case, async: true

  alias Cordial.{Channel, Device, Error, Lockdown, Monitor, Syslog}
  alias Cordial.Test.{MockUsbmuxd, Sync}
  alias Cordial.Wire.LengthFrame

  setup_all do
    {:ok, tls: MockUsbmuxd.tls_materials()}
  end

  defp start_mock(opts) do
    {:ok, mock} = MockUsbmuxd.start_link(opts)
    on_exit(fn -> MockUsbmuxd.stop(mock) end)
    {mock, MockUsbmuxd.endpoint(mock)}
  end

  defp ioregistry_handler(mode, sock) do
    recv_exact = fn
      0 -> {:ok, <<>>}
      n -> if(mode == :ssl, do: :ssl.recv(sock, n, 5_000), else: :gen_tcp.recv(sock, n, 5_000))
    end

    send_fn = fn data ->
      if(mode == :ssl, do: :ssl.send(sock, data), else: :gen_tcp.send(sock, data))
    end

    with {:ok, <<len::unsigned-big-32>>} <- recv_exact.(4),
         {:ok, body} <- recv_exact.(len),
         {:ok, %{"Request" => "IORegistry"}} <- LengthFrame.decode_raw_plist(body),
         {:ok, resp} <-
           LengthFrame.encode_plist(%{
             "Status" => "Success",
             "Diagnostics" => %{"IORegistry" => %{"Name" => "Root"}}
           }) do
      send_fn.(resp)
    end
  end

  describe "README quick-start flows" do
    test "handles empty device list", %{} do
      {_mock, ep} = start_mock(devices: [])

      result =
        case Cordial.devices(endpoint: ep) do
          {:ok, []} ->
            {:error, :no_devices}

          {:ok, [device | _rest]} ->
            Cordial.with_session(device, fn session ->
              Lockdown.get_value(session, key: "DeviceName")
            end)

          {:error, %Error{} = error} ->
            {:error, error}
        end

      assert result == {:error, :no_devices}
    end

    test "discovers device, reads DeviceName with with_session/2, and omits credentials from inspect",
         %{tls: tls} do
      udid = "UDID-README-1"

      {_mock, ep} =
        start_mock(
          devices: [%{id: 1, udid: udid, connection_type: "USB"}],
          pair_records: %{udid => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{values: %{{nil, "DeviceName"} => "Demo iPhone"}}
        )

      {:ok, [device | _rest]} = Cordial.devices(endpoint: ep)
      assert %Device{udid: ^udid} = device

      {:ok, name} =
        Cordial.with_session(device, fn session ->
          inspected = inspect(session)
          assert inspected == "#Cordial.Session<#{udid}>"
          refute inspected =~ "HostPrivateKey"
          refute inspected =~ "BEGIN"

          Lockdown.get_value(session, key: "DeviceName")
        end)

      assert name == "Demo iPhone"
    end

    test "explicit connect/2, start_session/2, get_value/2, and stop_session/2 flow",
         %{tls: tls} do
      udid = "UDID-README-2"

      {_mock, ep} =
        start_mock(
          devices: [%{id: 2, udid: udid, connection_type: "USB"}],
          pair_records: %{udid => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{values: %{{nil, "DeviceName"} => "Explicit iPhone"}}
        )

      {:ok, device} = Cordial.device(udid, endpoint: ep)
      {:ok, conn} = Lockdown.connect(device)
      {:ok, session} = Lockdown.start_session(conn)
      assert {:ok, "Explicit iPhone"} = Lockdown.get_value(session, key: "DeviceName")
      assert :ok = Lockdown.stop_session(session)
    end

    test "atomic Monitor subscription under a supervisor receives attach and detach events" do
      name = :"readme_monitor_#{System.unique_integer([:positive])}"
      {mock, ep} = start_mock(devices: [])

      {:ok, sup} =
        Supervisor.start_link([{Monitor, name: name, endpoint: ep}], strategy: :one_for_one)

      on_exit(fn -> if Process.alive?(sup), do: Supervisor.stop(sup) end)

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(name, tag)

      :ok =
        MockUsbmuxd.attach_device(mock, %{id: 10, udid: "UDID-HOTPLUG", connection_type: "USB"})

      assert_receive {^tag, {:attached, %Device{udid: "UDID-HOTPLUG"}}}, 5_000

      :ok = MockUsbmuxd.detach_device(mock, 10)
      assert_receive {^tag, {:detached, %Device{udid: "UDID-HOTPLUG"}}}, 5_000

      assert :ok = Monitor.unsubscribe(name, tag)
    end

    test "bounded Syslog.stream/2 read and close/1 cleanup including zero-take", %{tls: tls} do
      udid = "UDID-README-SYSLOG"

      syslog_handler = fn mode, sock ->
        send_fn = fn data ->
          if(mode == :ssl, do: :ssl.send(sock, data), else: :gen_tcp.send(sock, data))
        end

        send_fn.("line-1\0line-2\0line-3\0")
      end

      {_mock, ep} =
        start_mock(
          devices: [%{id: 3, udid: udid, connection_type: "USB"}],
          pair_records: %{udid => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{port: 54_001, ssl?: false, handler: syslog_handler}
            }
          }
        )

      {:ok, device} = Cordial.device(udid, endpoint: ep)

      {:ok, stream} = Syslog.stream(device, recv_timeout: 5_000)

      entries =
        try do
          Enum.take(stream, 2)
        after
          Syslog.close(stream)
        end

      assert entries == ["line-1", "line-2"]
      Sync.assert_no_syslog_workers(stream.tag)

      {:ok, skipped} = Syslog.stream(device, recv_timeout: 5_000)

      empty =
        try do
          Enum.take(skipped, 0)
        after
          Syslog.close(skipped)
        end

      assert empty == []
      Sync.assert_no_syslog_workers(skipped.tag)
    end

    test "raw connect/3 tunnel vs named with_service/4", %{tls: tls} do
      udid = "UDID-README-SVC"

      {_mock, ep} =
        start_mock(
          devices: [%{id: 4, udid: udid, connection_type: "USB"}],
          pair_records: %{udid => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          port_handlers: %{
            {4, 8100} => {:with_banner, "hello-raw", fn _ -> :ok end}
          },
          lockdown: %{
            services: %{
              "com.apple.mobile.diagnostics_relay" => %{
                port: 54_002,
                ssl?: true,
                handler: &ioregistry_handler/2
              }
            }
          }
        )

      {:ok, device} = Cordial.device(udid, endpoint: ep)

      raw =
        with {:ok, channel} <- Cordial.connect(device, 8100) do
          try do
            Channel.recv(channel, 0, 1_000)
          after
            Channel.close(channel)
          end
        end

      assert raw == {:ok, "hello-raw"}

      svc =
        Cordial.with_service(
          device,
          "com.apple.mobile.diagnostics_relay",
          [timeout: 5_000],
          fn channel ->
            result = Channel.request_plist(channel, %{"Request" => "IORegistry"}, 5_000)
            _ = Channel.request_plist(channel, %{"Request" => "Goodbye"}, 1_000)
            result
          end
        )

      assert svc ==
               {:ok,
                %{"Status" => "Success", "Diagnostics" => %{"IORegistry" => %{"Name" => "Root"}}}}
    end

    test "error handling matches documented structured Error patterns" do
      {_mock, ep} = start_mock(devices: [])

      result =
        case Cordial.with_session("MISSING-UDID", [endpoint: ep], fn s ->
               Lockdown.get_value(s, key: "DeviceName")
             end) do
          {:ok, name} -> {:ok, name}
          {:error, %Error{reason: :device_not_found}} -> {:error, :not_attached}
          {:error, %Error{} = error} -> {:error, Exception.message(error)}
        end

      assert result == {:error, :not_attached}
    end
  end
end
