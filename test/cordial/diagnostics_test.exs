defmodule Cordial.DiagnosticsTest do
  use ExUnit.Case, async: true

  alias Cordial.{Device, Diagnostics, Error, Lockdown}
  alias Cordial.Test.{MockUsbmuxd, Sync}
  alias Cordial.Wire.LengthFrame

  @service "com.apple.mobile.diagnostics_relay"

  setup_all do
    {:ok, tls: MockUsbmuxd.tls_materials()}
  end

  defp start_diagnostics_mock(opts) do
    test_pid = self()
    tls = Keyword.fetch!(opts, :tls)
    devices = Keyword.get(opts, :devices, [%{id: 1, udid: "UDID-DIAG-1", connection_type: "USB"}])
    ssl? = Keyword.get(opts, :ssl?, true)
    port = Keyword.get(opts, :port, 54_100)
    responder = Keyword.get(opts, :responder, &default_responder/1)
    include_service? = Keyword.get(opts, :include_service?, true)
    lockdown_opts = Keyword.get(opts, :lockdown, %{})
    notify = Keyword.get(opts, :notify)

    pair_records =
      Map.new(devices, fn dev -> {dev.udid, tls.pair_record_map} end)

    services =
      if include_service? do
        %{
          @service => %{
            port: port,
            ssl?: ssl?,
            handler: fn mode, sock ->
              diagnostics_loop(mode, sock, responder, test_pid)
            end
          }
        }
      else
        %{}
      end

    {:ok, mock} =
      MockUsbmuxd.start_link(
        devices: devices,
        pair_records: pair_records,
        server_ssl_opts: tls.server_ssl_opts,
        lockdown: Map.put(lockdown_opts, :services, services),
        notify: notify
      )

    on_exit(fn -> MockUsbmuxd.stop(mock) end)
    {mock, MockUsbmuxd.endpoint(mock)}
  end

  defp diagnostics_loop(mode, sock, responder, test_pid) do
    case recv_plist(mode, sock) do
      {:ok, req} ->
        send(test_pid, {:diag_request, mode, req})

        case responder.(req) do
          {:reply, resp} ->
            :ok = send_plist(mode, sock, resp)
            diagnostics_loop(mode, sock, responder, test_pid)

          {:reply_and_close, resp} ->
            :ok = send_plist(mode, sock, resp)
            :ok

          :stall ->
            _ = recv_exact(mode, sock, 1)
            :ok

          :close ->
            :ok
        end

      {:error, _reason} ->
        :ok
    end
  end

  defp default_responder(%{"Request" => "Goodbye"}) do
    {:reply_and_close, %{"Status" => "Success"}}
  end

  defp default_responder(%{"Request" => req}) when req in ["Restart", "Shutdown", "Sleep"] do
    {:reply, %{"Status" => "Success"}}
  end

  defp default_responder(%{"Request" => "IORegistry"} = req) do
    entry = %{
      "IOObjectClass" => Map.get(req, "EntryClass", "IOService"),
      "IORegistryEntryName" => Map.get(req, "EntryName", "Root"),
      "Plane" => Map.get(req, "CurrentPlane", "IOService")
    }

    {:reply, %{"Status" => "Success", "Diagnostics" => %{"IORegistry" => entry}}}
  end

  defp default_responder(%{"Request" => "MobileGestalt", "MobileGestaltKeys" => keys}) do
    values =
      keys
      |> Map.new(fn
        "ProductType" -> {"ProductType", "iPhone16,1"}
        "HardwarePlatform" -> {"HardwarePlatform", "t8130"}
        key -> {key, "val:#{key}"}
      end)
      |> Map.put("Status", "Success")

    {:reply, %{"Status" => "Success", "Diagnostics" => %{"MobileGestalt" => values}}}
  end

  defp recv_plist(mode, sock) do
    with {:ok, <<len::unsigned-big-32>>} <- recv_exact(mode, sock, 4),
         {:ok, body} <- recv_exact(mode, sock, len) do
      LengthFrame.decode_raw_plist(body)
    end
  end

  defp send_plist(mode, sock, payload) do
    {:ok, frame} = LengthFrame.encode_plist(payload)
    if mode == :ssl, do: :ssl.send(sock, frame), else: :gen_tcp.send(sock, frame)
  end

  defp recv_exact(_mode, _sock, 0), do: {:ok, <<>>}
  defp recv_exact(:tcp, sock, n), do: :gen_tcp.recv(sock, n, 5_000)
  defp recv_exact(:ssl, sock, n), do: :ssl.recv(sock, n, 5_000)

  describe "power actions (restart/2, shutdown/2, sleep/2)" do
    test "sends Restart, Shutdown, and Sleep requests followed by Goodbye", %{tls: tls} do
      {_mock, ep} = start_diagnostics_mock(tls: tls)

      assert :ok == Diagnostics.restart("UDID-DIAG-1", endpoint: ep)
      assert_receive {:diag_request, :ssl, %{"Request" => "Restart"}}, 5_000
      assert_receive {:diag_request, :ssl, %{"Request" => "Goodbye"}}, 5_000

      assert :ok == Diagnostics.shutdown("UDID-DIAG-1", endpoint: ep)
      assert_receive {:diag_request, :ssl, %{"Request" => "Shutdown"}}, 5_000
      assert_receive {:diag_request, :ssl, %{"Request" => "Goodbye"}}, 5_000

      assert :ok == Diagnostics.sleep("UDID-DIAG-1", endpoint: ep)
      assert_receive {:diag_request, :ssl, %{"Request" => "Sleep"}}, 5_000
      assert_receive {:diag_request, :ssl, %{"Request" => "Goodbye"}}, 5_000
    end

    test "succeeds if the device closes the channel immediately after replying Success", %{
      tls: tls
    } do
      responder = fn
        %{"Request" => "Restart"} -> {:reply_and_close, %{"Status" => "Success"}}
      end

      {_mock, ep} = start_diagnostics_mock(tls: tls, responder: responder)

      assert :ok == Diagnostics.restart("UDID-DIAG-1", endpoint: ep)
      assert_receive {:diag_request, :ssl, %{"Request" => "Restart"}}, 5_000
    end

    test "returns :diagnostics_error on non-Success status and still sends Goodbye", %{tls: tls} do
      responder = fn
        %{"Request" => "Sleep"} -> {:reply, %{"Status" => "Failure"}}
        %{"Request" => "Goodbye"} -> {:reply_and_close, %{"Status" => "Success"}}
      end

      {_mock, ep} = start_diagnostics_mock(tls: tls, responder: responder)

      assert {:error, %Error{reason: :diagnostics_error, detail: "Failure"}} =
               Diagnostics.sleep("UDID-DIAG-1", endpoint: ep)

      assert_receive {:diag_request, :ssl, %{"Request" => "Sleep"}}, 5_000
      assert_receive {:diag_request, :ssl, %{"Request" => "Goodbye"}}, 5_000
    end
  end

  describe "ioregistry/2" do
    test "queries full IORegistry and supports plane:, name:, and class: options without colliding with Lockdown :name",
         %{tls: tls} do
      {_mock, ep} = start_diagnostics_mock(tls: tls)

      assert {:ok, %{"IOObjectClass" => "IOService", "IORegistryEntryName" => "Root"}} =
               Diagnostics.ioregistry("UDID-DIAG-1", endpoint: ep)

      assert_receive {:diag_request, :ssl, %{"Request" => "IORegistry"} = bare_req}, 5_000
      assert map_size(bare_req) == 1
      assert_receive {:diag_request, :ssl, %{"Request" => "Goodbye"}}, 5_000

      assert {:ok,
              %{
                "IOObjectClass" => "IOPMPowerSource",
                "IORegistryEntryName" => "AppleARMPMUCharger",
                "Plane" => "IODeviceTree"
              }} =
               Diagnostics.ioregistry(
                 "UDID-DIAG-1",
                 endpoint: ep,
                 plane: "IODeviceTree",
                 name: "AppleARMPMUCharger",
                 class: "IOPMPowerSource"
               )

      assert_receive {:diag_request, :ssl,
                      %{
                        "Request" => "IORegistry",
                        "CurrentPlane" => "IODeviceTree",
                        "EntryName" => "AppleARMPMUCharger",
                        "EntryClass" => "IOPMPowerSource"
                      }},
                     5_000

      assert_receive {:diag_request, :ssl, %{"Request" => "Goodbye"}}, 5_000

      # Explicit nil filters are omitted from the wire request
      assert {:ok, _} =
               Diagnostics.ioregistry("UDID-DIAG-1",
                 endpoint: ep,
                 plane: nil,
                 name: nil,
                 class: nil
               )

      assert_receive {:diag_request, :ssl, %{"Request" => "IORegistry"} = nil_req}, 5_000
      assert map_size(nil_req) == 1
      assert_receive {:diag_request, :ssl, %{"Request" => "Goodbye"}}, 5_000
    end

    test "returns {:ok, %{}} when Diagnostics map is empty and errors on failure status", %{
      tls: tls
    } do
      responder = fn
        %{"Request" => "IORegistry", "EntryName" => "Missing"} ->
          {:reply, %{"Status" => "Success", "Diagnostics" => %{}}}

        %{"Request" => "IORegistry"} ->
          {:reply, %{"Status" => "UnknownRequest"}}

        %{"Request" => "Goodbye"} ->
          {:reply_and_close, %{"Status" => "Success"}}
      end

      {_mock, ep} = start_diagnostics_mock(tls: tls, responder: responder)

      assert {:ok, %{}} ==
               Diagnostics.ioregistry("UDID-DIAG-1", endpoint: ep, name: "Missing")

      assert_receive {:diag_request, :ssl, %{"Request" => "Goodbye"}}, 5_000

      assert {:error, %Error{reason: :diagnostics_error, detail: "UnknownRequest"}} =
               Diagnostics.ioregistry("UDID-DIAG-1", endpoint: ep)

      assert_receive {:diag_request, :ssl, %{"Request" => "Goodbye"}}, 5_000
    end
  end

  describe "mobilegestalt/3" do
    test "queries requested keys, strips envelope Status, and sends Goodbye", %{tls: tls} do
      {_mock, ep} = start_diagnostics_mock(tls: tls)

      assert {:ok, %{"ProductType" => "iPhone16,1", "HardwarePlatform" => "t8130"} = values} =
               Diagnostics.mobilegestalt("UDID-DIAG-1", ["ProductType", "HardwarePlatform"],
                 endpoint: ep
               )

      refute Map.has_key?(values, "Status")

      assert_receive {:diag_request, :ssl,
                      %{
                        "Request" => "MobileGestalt",
                        "MobileGestaltKeys" => ["ProductType", "HardwarePlatform"]
                      }},
                     5_000

      assert_receive {:diag_request, :ssl, %{"Request" => "Goodbye"}}, 5_000
    end

    test "propagates nested MobileGestalt status errors (e.g. MobileGestaltDeprecated) and top-level errors",
         %{tls: tls} do
      responder = fn
        %{"Request" => "MobileGestalt", "MobileGestaltKeys" => ["DeprecatedKey"]} ->
          {:reply,
           %{
             "Status" => "Success",
             "Diagnostics" => %{"MobileGestalt" => %{"Status" => "MobileGestaltDeprecated"}}
           }}

        %{"Request" => "MobileGestalt", "MobileGestaltKeys" => ["TopLevelFail"]} ->
          {:reply, %{"Status" => "Failure"}}

        %{"Request" => "Goodbye"} ->
          {:reply_and_close, %{"Status" => "Success"}}
      end

      {_mock, ep} = start_diagnostics_mock(tls: tls, responder: responder)

      assert {:error, %Error{reason: :diagnostics_error, detail: "MobileGestaltDeprecated"}} =
               Diagnostics.mobilegestalt("UDID-DIAG-1", ["DeprecatedKey"], endpoint: ep)

      assert_receive {:diag_request, :ssl, %{"Request" => "Goodbye"}}, 5_000

      assert {:error, %Error{reason: :diagnostics_error, detail: "Failure"}} =
               Diagnostics.mobilegestalt("UDID-DIAG-1", ["TopLevelFail"], endpoint: ep)

      assert_receive {:diag_request, :ssl, %{"Request" => "Goodbye"}}, 5_000
    end
  end

  describe "polymorphic targets and channel transport modes" do
    test "accepts %Cordial.Device{}, UDID, and active Cordial.Lockdown pid/name without closing reused session",
         %{tls: tls} do
      dev_cfg = %{id: 7, udid: "UDID-POLY-7", connection_type: "USB"}
      dev_struct = %Device{id: 7, udid: "UDID-POLY-7", connection_type: :usb}

      {mock, ep} = start_diagnostics_mock(tls: tls, devices: [dev_cfg], ssl?: false, port: 54_200)

      # 1. %Device{} skips ListDevices and closes ephemeral session
      MockUsbmuxd.clear_events(mock)

      assert {:ok, %{"ProductType" => "iPhone16,1"}} =
               Diagnostics.mobilegestalt(dev_struct, ["ProductType"], endpoint: ep)

      assert_receive {:diag_request, :tcp, %{"Request" => "MobileGestalt"}}, 5_000
      assert_receive {:diag_request, :tcp, %{"Request" => "Goodbye"}}, 5_000

      events = MockUsbmuxd.events(mock)
      refute :list_devices in events
      assert {:stop_session, "MOCK-SESSION-001"} in events

      # 2. Active Cordial.Lockdown pid and registered name are reused without StopSession
      name = :"diag_lockdown_#{System.unique_integer([:positive])}"
      {:ok, conn} = Lockdown.open("UDID-POLY-7", endpoint: ep, name: name)
      on_exit(fn -> Lockdown.stop(conn) end)
      assert :ok == Lockdown.start_session(conn)
      MockUsbmuxd.clear_events(mock)

      assert {:ok, %{"Plane" => "IOPower"}} = Diagnostics.ioregistry(conn, plane: "IOPower")
      assert_receive {:diag_request, :tcp, %{"Request" => "IORegistry"}}, 5_000
      assert_receive {:diag_request, :tcp, %{"Request" => "Goodbye"}}, 5_000

      assert :ok == Diagnostics.sleep(name)
      assert_receive {:diag_request, :tcp, %{"Request" => "Sleep"}}, 5_000
      assert_receive {:diag_request, :tcp, %{"Request" => "Goodbye"}}, 5_000

      refute Enum.any?(MockUsbmuxd.events(mock), &match?({:stop_session, _}, &1))
      assert {:ok, "Mock iPhone"} == Lockdown.get_value(conn, key: "DeviceName")
    end
  end

  describe "error handling and validation" do
    test "propagates StartService errors and returns :invalid_frame on unexpected response shapes",
         %{tls: tls} do
      {_mock, missing_ep} = start_diagnostics_mock(tls: tls, include_service?: false)

      assert {:error, %Error{reason: :lockdown_error, detail: "InvalidService"}} =
               Diagnostics.restart("UDID-DIAG-1", endpoint: missing_ep)

      responder = fn
        %{"Request" => "Restart"} ->
          {:reply, %{"Unexpected" => true}}

        %{"Request" => "IORegistry"} ->
          {:reply, %{"Status" => "Success"}}

        %{"Request" => "MobileGestalt"} ->
          {:reply, %{"Status" => "Success", "Diagnostics" => %{}}}

        %{"Request" => "Goodbye"} ->
          {:reply_and_close, %{"Status" => "Success"}}
      end

      {_mock, bad_ep} = start_diagnostics_mock(tls: tls, responder: responder)

      assert {:error, %Error{reason: :invalid_frame, detail: :unexpected_diagnostics_response}} =
               Diagnostics.restart("UDID-DIAG-1", endpoint: bad_ep)

      assert {:error, %Error{reason: :invalid_frame, detail: :unexpected_diagnostics_response}} =
               Diagnostics.ioregistry("UDID-DIAG-1", endpoint: bad_ep)

      assert {:error, %Error{reason: :invalid_frame, detail: :unexpected_diagnostics_response}} =
               Diagnostics.mobilegestalt("UDID-DIAG-1", ["ProductType"], endpoint: bad_ep)
    end

    test "respects :timeout on stalled primary requests and bounds stalled Goodbye cleanup", %{
      tls: tls
    } do
      responder = fn
        %{"Request" => "Restart"} -> :stall
        %{"Request" => "Sleep"} -> {:reply, %{"Status" => "Success"}}
        %{"Request" => "Goodbye"} -> :stall
      end

      {_mock, ep} =
        start_diagnostics_mock(
          tls: tls,
          ssl?: false,
          lockdown: %{enable_session_ssl?: false},
          responder: responder
        )

      # Open and authenticate the Lockdown session outside the tight timeout budget
      # so the timeout tests stalled Restart / Goodbye rather than TLS setup latency.
      {:ok, conn} = Lockdown.open("UDID-DIAG-1", endpoint: ep)
      on_exit(fn -> Lockdown.stop(conn) end)
      assert :ok == Lockdown.start_session(conn)

      assert {:error, %Error{reason: :timeout}} =
               Diagnostics.restart(conn, timeout: 500)

      assert_receive {:diag_request, :tcp, %{"Request" => "Restart"}}, 5_000
      refute_receive {:diag_request, :tcp, %{"Request" => "Goodbye"}}, 50

      # Stalled Goodbye still returns :ok once the bounded cleanup wait expires
      started_ms = System.monotonic_time(:millisecond)
      assert :ok == Diagnostics.sleep(conn, timeout: 500)
      elapsed_ms = System.monotonic_time(:millisecond) - started_ms
      assert elapsed_ms < 1_800
      assert_receive {:diag_request, :tcp, %{"Request" => "Sleep"}}, 5_000
      assert_receive {:diag_request, :tcp, %{"Request" => "Goodbye"}}, 5_000
    end

    test "honors tight :timeout when ephemeral Lockdown StopSession stalls and cleans up worker",
         %{tls: tls} do
      dev_struct = %Device{id: 1, udid: "UDID-DIAG-1", connection_type: :usb}

      {_mock, ep} =
        start_diagnostics_mock(
          tls: tls,
          ssl?: false,
          notify: self(),
          lockdown: %{enable_session_ssl?: false, stall_stop_session?: true}
        )

      custom_sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})
      started_ms = System.monotonic_time(:millisecond)

      assert {:error, %Error{reason: :timeout}} =
               Diagnostics.restart(dev_struct,
                 endpoint: ep,
                 pair_record: tls.pair_record,
                 supervisor: custom_sup,
                 timeout: 600
               )

      elapsed_ms = System.monotonic_time(:millisecond) - started_ms
      assert elapsed_ms < 2_500
      assert_receive {:mock_event, {:connect, 1, 54_100}}, 5_000
      assert_receive {:mock_event, {:stop_session, "MOCK-SESSION-001"}}, 5_000
      refute_receive {:diag_request, _, %{"Request" => "Restart"}}, 50
      Sync.assert_no_children(custom_sup)
    end

    test "validates options and arguments without performing I/O" do
      assert {:error, %Error{reason: :invalid_option}} = Diagnostics.restart("UDID", :bad_opts)
      assert {:error, %Error{reason: :invalid_option}} = Diagnostics.shutdown("UDID", timeout: -1)
      assert {:error, %Error{reason: :invalid_option}} = Diagnostics.sleep("UDID", [:not_kw])

      assert {:error, %Error{reason: :invalid_option, detail: {:plane, ""}}} =
               Diagnostics.ioregistry("UDID", plane: "")

      assert {:error, %Error{reason: :invalid_option, detail: {:name, 123}}} =
               Diagnostics.ioregistry("UDID", name: 123)

      assert {:error, %Error{reason: :invalid_option, detail: {:class, :atom}}} =
               Diagnostics.ioregistry("UDID", class: :atom)

      assert {:error, %Error{reason: :invalid_argument, detail: {:keys, []}}} =
               Diagnostics.mobilegestalt("UDID", [])

      assert {:error, %Error{reason: :invalid_argument}} =
               Diagnostics.mobilegestalt("UDID", "ProductType")

      assert {:error, %Error{reason: :invalid_argument}} =
               Diagnostics.mobilegestalt("UDID", ["ProductType", ""])

      assert {:error, %Error{reason: :invalid_argument}} =
               Diagnostics.mobilegestalt("UDID", ["ProductType" | :tail])

      assert {:error, %Error{reason: :invalid_option}} =
               Diagnostics.mobilegestalt("UDID", ["ProductType"], :bad_opts)

      assert {:error, %Error{reason: :invalid_target}} = Diagnostics.restart(12_345)
    end
  end
end
