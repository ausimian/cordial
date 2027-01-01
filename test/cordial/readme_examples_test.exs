defmodule Cordial.ReadmeExamplesTest do
  use ExUnit.Case, async: true

  alias Cordial.{AFC, Channel, Device, Error, Lockdown, Monitor, Syslog}
  alias Cordial.Test.{MockUsbmuxd, Sync}
  alias Cordial.Transport.SmolNet, as: SmolNetTransport
  alias Cordial.Wire.{AFCFrame, LengthFrame}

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
           }),
         :ok <- send_fn.(resp),
         {:ok, <<goodbye_len::unsigned-big-32>>} <- recv_exact.(4),
         {:ok, goodbye_body} <- recv_exact.(goodbye_len),
         {:ok, %{"Request" => "Goodbye"}} <- LengthFrame.decode_raw_plist(goodbye_body),
         {:ok, goodbye_resp} <- LengthFrame.encode_plist(%{"Status" => "Success"}) do
      send_fn.(goodbye_resp)
    end
  end

  defp read_device_name_mapped(udid, ep) do
    case Cordial.with_session(udid, [endpoint: ep], &Lockdown.get_value(&1, key: "DeviceName")) do
      {:ok, name} ->
        {:ok, name}

      {:error, %Error{reason: :device_not_found}} ->
        {:error, :not_attached}

      {:error, %Error{reason: :pair_record_not_found}} ->
        {:error, :not_paired}

      {:error, %Error{reason: :lockdown_error, detail: "PasswordProtected"}} ->
        {:error, :unlock_device}

      {:error, %Error{reason: reason}} when reason in [:timeout, :closed] ->
        {:error, reason}

      {:error, %Error{} = error} ->
        {:error, Exception.message(error)}
    end
  end

  describe "README quick-start flows" do
    test "handles empty device list" do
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
          assert inspect(session) == "#Cordial.Session<#{udid}>"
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
      assert {:error, %Error{reason: :closed}} = Lockdown.get_value(session, key: "DeviceName")
    end

    test "atomic Monitor subscription under a supervisor receives attach and detach events" do
      name = :"readme_monitor_#{System.unique_integer([:positive])}"
      {mock, ep} = start_mock(devices: [])

      _pid = start_supervised!({Monitor, name: name, endpoint: ep})

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(name, tag)

      :ok =
        MockUsbmuxd.attach_device(mock, %{id: 10, udid: "UDID-HOTPLUG", connection_type: "USB"})

      assert_receive {^tag, {:attached, %Device{udid: "UDID-HOTPLUG"}}}, 5_000

      :ok = MockUsbmuxd.detach_device(mock, 10)
      assert_receive {^tag, {:detached, %Device{udid: "UDID-HOTPLUG"}}}, 5_000

      assert :ok = Monitor.unsubscribe(name, tag)
    end

    test "scoped Syslog.with_stream/3 and explicit stream/2 + close/1 cleanup including zero-take",
         %{tls: tls} do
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

      scoped_entries =
        Syslog.with_stream(device, [recv_timeout: 5_000], fn stream ->
          send(self(), {:scoped_tag, stream.tag})
          Enum.take(stream, 2)
        end)

      assert scoped_entries == ["line-1", "line-2"]
      assert_received {:scoped_tag, scoped_tag}
      Sync.assert_no_syslog_workers(scoped_tag)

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

      {mock, ep} =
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
      :ok = MockUsbmuxd.clear_events(mock)

      raw =
        with {:ok, channel} <- Cordial.connect(device, 8100) do
          refute channel.ssl?

          try do
            Channel.recv(channel, 0, 1_000)
          after
            Channel.close(channel)
          end
        end

      assert raw == {:ok, "hello-raw"}

      assert MockUsbmuxd.events(mock) == [{:connect, 4, 8100}]

      svc =
        Cordial.with_service(
          device,
          "com.apple.mobile.diagnostics_relay",
          [timeout: 5_000],
          fn channel ->
            assert channel.ssl?
            result = Channel.request_plist(channel, %{"Request" => "IORegistry"}, 5_000)
            goodbye = Channel.request_plist(channel, %{"Request" => "Goodbye"}, 1_000)
            assert goodbye == {:ok, %{"Status" => "Success"}}
            result
          end
        )

      assert svc ==
               {:ok,
                %{"Status" => "Success", "Diagnostics" => %{"IORegistry" => %{"Name" => "Root"}}}}
    end

    test "error handling matches documented structured Error patterns", %{tls: tls} do
      {_mock, missing_ep} = start_mock(devices: [])
      assert read_device_name_mapped("MISSING-UDID", missing_ep) == {:error, :not_attached}

      {_mock, unpaired_ep} =
        start_mock(
          devices: [%{id: 5, udid: "UDID-UNPAIRED", connection_type: "USB"}],
          pair_records: %{}
        )

      assert read_device_name_mapped("UDID-UNPAIRED", unpaired_ep) == {:error, :not_paired}

      {_mock, locked_ep} =
        start_mock(
          devices: [%{id: 6, udid: "UDID-LOCKED", connection_type: "USB"}],
          pair_records: %{"UDID-LOCKED" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{start_session_error: "PasswordProtected"}
        )

      assert read_device_name_mapped("UDID-LOCKED", locked_ep) == {:error, :unlock_device}
    end

    test "read-only AFC quick-start example lists dir, stats DCIM, and reads bounded file", %{
      tls: tls
    } do
      udid = "UDID-README-AFC"

      afc_handler = fn mode, sock ->
        recv_exact = fn
          0 ->
            {:ok, <<>>}

          n ->
            if(mode == :ssl, do: :ssl.recv(sock, n, 5_000), else: :gen_tcp.recv(sock, n, 5_000))
        end

        send_fn = fn data ->
          if(mode == :ssl, do: :ssl.send(sock, data), else: :gen_tcp.send(sock, data))
        end

        loop = fn loop ->
          with {:ok, hdr_bytes} <- recv_exact.(AFCFrame.header_size()),
               {:ok, header} <- AFCFrame.decode_header(hdr_bytes),
               {:ok, body} <- recv_exact.(header.entire_length - AFCFrame.header_size()),
               {:ok, req} <- AFCFrame.decode_body(header, body) do
            {:ok, reply} =
              case req.operation do
                0x03 ->
                  AFCFrame.encode_raw(
                    AFCFrame.op_data(),
                    req.packet_num,
                    <<>>,
                    ".\0..\0DCIM\0hello.txt\0"
                  )

                0x0A ->
                  AFCFrame.encode_raw(
                    AFCFrame.op_data(),
                    req.packet_num,
                    <<>>,
                    "st_ifmt\0S_IFDIR\0"
                  )

                0x0D ->
                  AFCFrame.encode_raw(
                    AFCFrame.op_file_open_res(),
                    req.packet_num,
                    <<1::unsigned-little-64>>,
                    <<>>
                  )

                0x0F ->
                  if Process.put(:readme_afc_read_done, true) do
                    AFCFrame.encode_raw(AFCFrame.op_data(), req.packet_num, <<>>, <<>>)
                  else
                    AFCFrame.encode_raw(AFCFrame.op_data(), req.packet_num, <<>>, "hello")
                  end

                0x14 ->
                  AFCFrame.encode_raw(
                    AFCFrame.op_status(),
                    req.packet_num,
                    <<0::unsigned-little-64>>,
                    <<>>
                  )
              end

            :ok = send_fn.(reply)
            loop.(loop)
          end
        end

        loop.(loop)
      end

      {_mock, ep} =
        start_mock(
          devices: [%{id: 7, udid: udid, connection_type: "USB"}],
          pair_records: %{udid => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.afc" => %{port: 54_003, ssl?: true, handler: afc_handler}
            }
          }
        )

      {:ok, device} = Cordial.device(udid, endpoint: ep)

      result =
        AFC.with_client(device, fn afc ->
          with {:ok, entries} <- AFC.list_dir(afc, "/"),
               {:ok, info} <- AFC.stat(afc, "/DCIM"),
               {:ok, bytes} <- AFC.read_file(afc, "/hello.txt", max_bytes: 65_536) do
            {:ok, %{entries: entries, dcim: info.type, bytes: bytes}}
          end
        end)

      assert result == {:ok, %{entries: ["DCIM", "hello.txt"], dcim: :directory, bytes: "hello"}}
    end

    if SmolNetTransport.available?() do
      alias Cordial.RSD
      alias Cordial.RSD.Tunnel
      alias Cordial.Test.MockCoreDeviceProxy
      alias Cordial.Wire.{HTTP2, XPC}

      test "RSD quick-start example opens tunnel, checks directory, and runs AFC over com.apple.afc.shim.remote",
           %{tls: tls} do
        udid = "UDID-README-RSD"
        afc_port = 56_410

        rsd_handler = fn sock ->
          preface = HTTP2.preface()

          try do
            :ok =
              :gen_tcp.send(
                sock,
                HTTP2.encode_frame!(
                  HTTP2.settings_frame(max_frame_size: 16_384, initial_window_size: 1_048_576)
                )
              )

            with {:ok, ^preface} <- :gen_tcp.recv(sock, byte_size(preface), 5_000) do
              drain_handshake = fn drain_handshake, h2_buf, xpc1 ->
                case :gen_tcp.recv(sock, 0, 5_000) do
                  {:ok, chunk} ->
                    {:ok, frames, next_h2} = HTTP2.feed(h2_buf, chunk)

                    next_xpc1 =
                      Enum.reduce(frames, xpc1, fn
                        %{type: :settings} = frame, acc ->
                          unless HTTP2.ack?(frame) do
                            _ =
                              :gen_tcp.send(sock, HTTP2.encode_frame!(HTTP2.settings_ack_frame()))
                          end

                          acc

                        %{type: :data, stream_id: 1, payload: data}, acc ->
                          <<acc::binary, data::binary>>

                        _other, acc ->
                          acc
                      end)

                    extract = fn extract, buf ->
                      case XPC.take_message(buf) do
                        {:ok, %{body: body}, _rest} when is_map(body) and map_size(body) > 0 ->
                          :ok

                        {:ok, _ctrl, rem1} ->
                          extract.(extract, rem1)

                        {:more, rem1} ->
                          {:more, rem1}
                      end
                    end

                    case extract.(extract, next_xpc1) do
                      :ok -> :ok
                      {:more, rem1} -> drain_handshake.(drain_handshake, next_h2, rem1)
                    end

                  {:error, _} ->
                    :error
                end
              end

              if drain_handshake.(drain_handshake, <<>>, <<>>) == :ok do
                peer_info = %{
                  "MessageType" => "Handshake",
                  "MessagingProtocolVersion" => {:unsigned, 7},
                  "Properties" => %{"UniqueDeviceID" => udid},
                  "Services" => %{
                    "com.apple.afc.shim.remote" => %{"Port" => Integer.to_string(afc_port)}
                  }
                }

                {:ok, ctrl} = XPC.encode_message(nil, 0, [])
                {:ok, reply} = XPC.encode_message(peer_info, 1, [])
                :ok = :gen_tcp.send(sock, HTTP2.encode_frame!(HTTP2.data_frame(1, ctrl)))
                :ok = :gen_tcp.send(sock, HTTP2.encode_frame!(HTTP2.data_frame(1, reply)))
                Process.sleep(50)
              end
            end
          after
            _ = :gen_tcp.close(sock)
          end
        end

        afc_shim_handler = fn sock ->
          with {:ok, <<len::unsigned-big-32>>} <- :gen_tcp.recv(sock, 4, 5_000),
               {:ok, body} <- :gen_tcp.recv(sock, len, 5_000),
               {:ok, %{"Request" => "RSDCheckin"}} <- LengthFrame.decode_raw_plist(body),
               {:ok, r1} <- LengthFrame.encode_plist(%{"Request" => "RSDCheckin"}),
               {:ok, r2} <- LengthFrame.encode_plist(%{"Request" => "StartService"}),
               :ok <- :gen_tcp.send(sock, r1),
               :ok <- :gen_tcp.send(sock, r2) do
            loop = fn loop ->
              with {:ok, hdr_bytes} <- :gen_tcp.recv(sock, AFCFrame.header_size(), 5_000),
                   {:ok, header} <- AFCFrame.decode_header(hdr_bytes),
                   {:ok, b} <-
                     :gen_tcp.recv(sock, header.entire_length - AFCFrame.header_size(), 5_000),
                   {:ok, req} <- AFCFrame.decode_body(header, b) do
                {:ok, reply} =
                  case req.operation do
                    0x03 ->
                      AFCFrame.encode_raw(
                        AFCFrame.op_data(),
                        req.packet_num,
                        <<>>,
                        ".\0..\0DCIM\0hello.txt\0"
                      )

                    0x0A ->
                      AFCFrame.encode_raw(
                        AFCFrame.op_data(),
                        req.packet_num,
                        <<>>,
                        "st_ifmt\0S_IFDIR\0"
                      )

                    0x0D ->
                      AFCFrame.encode_raw(
                        AFCFrame.op_file_open_res(),
                        req.packet_num,
                        <<1::unsigned-little-64>>,
                        <<>>
                      )

                    0x0F ->
                      if Process.put(:readme_rsd_afc_done, true) do
                        AFCFrame.encode_raw(AFCFrame.op_data(), req.packet_num, <<>>, <<>>)
                      else
                        AFCFrame.encode_raw(AFCFrame.op_data(), req.packet_num, <<>>, "hello")
                      end

                    0x14 ->
                      AFCFrame.encode_raw(
                        AFCFrame.op_status(),
                        req.packet_num,
                        <<0::unsigned-little-64>>,
                        <<>>
                      )
                  end

                :ok = :gen_tcp.send(sock, reply)
                loop.(loop)
              end
            end

            loop.(loop)
          end
        end

        {_mock, ep} =
          start_mock(
            devices: [%{id: 8, udid: udid, connection_type: "USB"}],
            pair_records: %{udid => tls.pair_record_map},
            server_ssl_opts: tls.server_ssl_opts,
            lockdown: %{
              services: %{
                Tunnel.service_name() => %{
                  port: 55_410,
                  ssl?: true,
                  handler:
                    MockCoreDeviceProxy.handler(
                      server_handler: rsd_handler,
                      extra_services: %{afc_port => afc_shim_handler}
                    )
                }
              }
            }
          )

        {:ok, device} = Cordial.device(udid, endpoint: ep)

        result =
          RSD.with_tunnel(device, [timeout: 10_000], fn rsd ->
            {:ok, services} = RSD.services(rsd)

            if Map.has_key?(services, "com.apple.afc.shim.remote") do
              RSD.with_service(rsd, "com.apple.afc.shim.remote", [timeout: 10_000], fn channel ->
                afc = AFC.from_channel(channel)

                with {:ok, entries} <- AFC.list_dir(afc, "/"),
                     {:ok, info} <- AFC.stat(afc, "/DCIM"),
                     {:ok, bytes} <- AFC.read_file(afc, "/hello.txt", max_bytes: 65_536) do
                  {:ok, %{entries: entries, dcim: info.type, bytes: bytes}}
                end
              end)
            else
              {:error, :afc_shim_not_advertised}
            end
          end)

        assert result ==
                 {:ok, %{entries: ["DCIM", "hello.txt"], dcim: :directory, bytes: "hello"}}
      end
    end
  end
end
