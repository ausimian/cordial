defmodule Cordial.RSDTest do
  use ExUnit.Case, async: true

  @compile {:no_warn_undefined, [SmolNet]}

  alias Cordial.{Device, Error, RSD}
  alias Cordial.RSD.Service
  alias Cordial.Transport.SmolNet, as: SmolNetTransport

  describe "Cordial.RSD.Service.from_wire/2" do
    test "parses Apple's nested Properties layout with string and integer ports and preserves raw metadata" do
      entry = %{
        "Entitlement" => "com.apple.private.CoreDevice.canInstallCustomerContent",
        "Port" => "56004",
        "Properties" => %{
          "Features" => ["com.apple.coredevice.feature.listapps"],
          "ServiceVersion" => 1,
          "UsesRemoteXPC" => true,
          "EncryptSocketData" => false
        }
      }

      assert {:ok,
              %Service{
                name: "com.apple.coredevice.appservice",
                port: 56_004,
                entitlement: "com.apple.private.CoreDevice.canInstallCustomerContent",
                uses_remote_xpc?: true,
                service_version: 1,
                features: ["com.apple.coredevice.feature.listapps"],
                properties: %{"EncryptSocketData" => false},
                raw: ^entry
              }} = Service.from_wire("com.apple.coredevice.appservice", entry)

      instruments = %{
        "Port" => 49_200,
        "Properties" => %{"version" => {:unsigned, 2}}
      }

      assert {:ok,
              %Service{
                port: 49_200,
                uses_remote_xpc?: false,
                service_version: 2,
                features: nil,
                raw: ^instruments
              }} = Service.from_wire("com.apple.instruments.dtservicehub", instruments)

      unsigned_port_entry = %{
        "Port" => {:unsigned, 56_004},
        "Properties" => %{
          "Features" => ["ok", 123]
        }
      }

      assert {:ok,
              %Service{
                port: 56_004,
                features: nil,
                raw: ^unsigned_port_entry
              }} = Service.from_wire("com.apple.unsigned", unsigned_port_entry)

      struct_props_entry = %{
        "Port" => 56_005,
        "Properties" => %Device{id: 1, udid: "STRUCT", connection_type: :usb}
      }

      assert {:ok,
              %Service{
                port: 56_005,
                properties: %{},
                features: nil,
                raw: ^struct_props_entry
              }} = Service.from_wire("com.apple.struct_props", struct_props_entry)

      for bad_entry <- [
            nil,
            %{},
            %Device{id: 1, udid: "STRUCT", connection_type: :usb},
            %{"Port" => 0},
            %{"Port" => 65_536},
            %{"Port" => {:unsigned, 0}},
            %{"Port" => {:unsigned, 65_536}},
            %{"Port" => {:unsigned, -1}},
            %{"Port" => "0"},
            %{"Port" => "65536"},
            %{"Port" => "+80"},
            %{"Port" => " 80"},
            %{"Port" => "abc"}
          ] do
        assert {:error, %Error{reason: :rsd_error}} = Service.from_wire("bad", bad_entry)
      end
    end
  end

  describe "option, endpoint, route, and redaction validation (with or without :smolnet)" do
    test "rejects unknown options, internal options, invalid endpoints, and never echoes option values" do
      device = %Device{id: 1, udid: "UDID-RSD-OPT", connection_type: :usb}
      secret = "super-secret-option-value-98765"

      for bad_opts <- [
            [unknown_opt: secret],
            [supervisor: Cordial.RSD.Supervisor],
            [stack_opts: [mtu: 1_500]],
            [consumer: self()],
            [channel: :not_allowed],
            [tunnel_provider: :not_allowed],
            [name: :not_allowed],
            [endpoint: secret],
            [endpoint: {:tcp, "127.0.0.1", 0}],
            [endpoint: {:local, ""}],
            [mtu: 1_279],
            [mtu: 65_576],
            [uuid: secret],
            [handshake: secret],
            [timeout: -1],
            [pair_record: secret]
          ] do
        err = assert_raise ArgumentError, fn -> RSD.open(device, bad_opts) end
        refute err.message =~ secret
      end

      assert_raise ArgumentError, fn -> RSD.open(device, :not_a_keyword_list) end
      assert_raise ArgumentError, fn -> RSD.open("UDID-RSD-OPT", endpoint: :bad) end
      assert_raise ArgumentError, fn -> RSD.open(:invalid_target) end

      assert_raise ArgumentError, fn ->
        RSD.with_tunnel(device, [unknown: secret], fn _ -> :ok end)
      end

      # Route conflict on discovered device raises before I/O or :smolnet check.
      discovered = %Device{
        id: 1,
        udid: "UDID-RSD-ORIGIN",
        origin: %{endpoint: {:local, "/tmp/origin.sock"}, transport: Cordial.Transport.Socket}
      }

      assert_raise ArgumentError, fn ->
        RSD.open(discovered, endpoint: {:local, "/tmp/other.sock"})
      end

      # Invalid handles raise ArgumentError.
      assert_raise ArgumentError, fn -> RSD.services(:not_a_handle) end
      assert_raise ArgumentError, fn -> RSD.info(:not_a_handle) end
      assert_raise ArgumentError, fn -> RSD.refresh(:not_a_handle) end
      assert_raise ArgumentError, fn -> RSD.close(:not_a_handle) end
      assert_raise ArgumentError, fn -> RSD.controlling_process(:not_a_handle, self()) end

      assert Exception.message(Error.new(:xpc_error, :goaway)) =~ "xpc error"
      assert Exception.message(Error.new(:rsd_error, :bad)) =~ "rsd error"
    end
  end

  if SmolNetTransport.available?() do
    alias Cordial.Lockdown
    alias Cordial.RSD.Tunnel
    alias Cordial.Test.{MockCoreDeviceProxy, MockUsbmuxd}
    alias Cordial.Wire.{HTTP2, XPC}

    setup_all do
      {:ok, tls: MockUsbmuxd.tls_materials()}
    end

    defp start_rsd_mock(tls, udid, rsd_server_handler, proxy_opts \\ []) do
      port = 55_000 + :rand.uniform(7_000)

      merged_proxy_opts =
        Keyword.merge(proxy_opts, server_handler: rsd_server_handler)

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
                handler: MockCoreDeviceProxy.handler(merged_proxy_opts)
              }
            }
          }
        )

      on_exit(fn -> MockUsbmuxd.stop(mock) end)
      {mock, MockUsbmuxd.endpoint(mock)}
    end

    # Reusable mock device-side `remoted` responder running over the device-side SmolNet stack.
    defp serve_mock_rsd(sock, reply_fun, opts \\ []) do
      preface = HTTP2.preface()
      server_first? = Keyword.get(opts, :server_first_settings?, true)

      try do
        if server_first? do
          :ok =
            :gen_tcp.send(
              sock,
              HTTP2.encode_frame!(
                HTTP2.settings_frame(max_frame_size: 16_384, initial_window_size: 1_048_576)
              )
            )
        end

        with {:ok, ^preface} <- :gen_tcp.recv(sock, byte_size(preface), 5_000) do
          if not server_first? do
            :ok =
              :gen_tcp.send(
                sock,
                HTTP2.encode_frame!(
                  HTTP2.settings_frame(max_frame_size: 16_384, initial_window_size: 1_048_576)
                )
              )
          end

          case recv_client_rsd_handshake(sock, <<>>, <<>>, <<>>) do
            {:ok, client_handshake} ->
              reply_fun.(sock, client_handshake)

            {:error, _} ->
              :ok
          end
        end
      after
        _ = :gen_tcp.close(sock)
      end
    end

    defp recv_client_rsd_handshake(sock, h2_buf, xpc1, xpc3) do
      case :gen_tcp.recv(sock, 0, 5_000) do
        {:ok, chunk} ->
          {:ok, frames, next_h2} = HTTP2.feed(h2_buf, chunk)

          {next_xpc1, next_xpc3} =
            Enum.reduce(frames, {xpc1, xpc3}, &process_server_handshake_frame(sock, &1, &2))

          case extract_non_empty_xpc(next_xpc1) do
            {:found, dict} -> {:ok, dict}
            {:more, rem1} -> recv_client_rsd_handshake(sock, next_h2, rem1, next_xpc3)
          end

        {:error, reason} ->
          {:error, reason}
      end
    end

    defp process_server_handshake_frame(sock, %{type: :settings} = frame, acc) do
      unless HTTP2.ack?(frame) do
        _ = :gen_tcp.send(sock, HTTP2.encode_frame!(HTTP2.settings_ack_frame()))
      end

      acc
    end

    defp process_server_handshake_frame(
           _sock,
           %{type: :data, stream_id: 1, payload: data},
           {b1, b3}
         ) do
      {<<b1::binary, data::binary>>, b3}
    end

    defp process_server_handshake_frame(
           _sock,
           %{type: :data, stream_id: 3, payload: data},
           {b1, b3}
         ) do
      {b1, <<b3::binary, data::binary>>}
    end

    defp process_server_handshake_frame(_sock, _other, acc), do: acc

    defp extract_non_empty_xpc(buf) do
      case XPC.take_message(buf) do
        {:ok, %{body: body}, _rest} when is_map(body) and map_size(body) > 0 ->
          {:found, body}

        {:ok, _control, rest} ->
          extract_non_empty_xpc(rest)

        {:more, rest} ->
          {:more, rest}
      end
    end

    defp send_peer_info(sock, peer_info) do
      {:ok, ctrl} = XPC.encode_message(nil, 0, [])
      {:ok, xpc_reply} = XPC.encode_message(peer_info, 1, [])
      :ok = :gen_tcp.send(sock, HTTP2.encode_frame!(HTTP2.data_frame(1, ctrl)))
      send_chunked_h2_data(sock, 1, xpc_reply, 16_384)
      Process.sleep(50)
    end

    defp send_chunked_h2_data(_sock, _sid, <<>>, _max), do: :ok

    defp send_chunked_h2_data(sock, sid, data, max) when byte_size(data) <= max do
      :ok = :gen_tcp.send(sock, HTTP2.encode_frame!(HTTP2.data_frame(sid, data)))
    end

    defp send_chunked_h2_data(sock, sid, data, max) do
      <<chunk::binary-size(max), rest::binary>> = data
      :ok = :gen_tcp.send(sock, HTTP2.encode_frame!(HTTP2.data_frame(sid, chunk)))
      send_chunked_h2_data(sock, sid, rest, max)
    end

    defp build_peer_info(udid, services) do
      %{
        "MessageType" => "Handshake",
        "MessagingProtocolVersion" => {:unsigned, 7},
        "Properties" => %{
          "UniqueDeviceID" => udid,
          "ProductVersion" => "18.2",
          "OSVersion" => "18.2"
        },
        "Services" => services
      }
    end

    describe "large catalogue, caching, same-UUID refresh, and cleanup" do
      test "fetches >16 KiB service directory, caches it, refreshes with stable UUID, hides internals, and cleans up",
           %{tls: tls} do
        test_pid = self()
        udid = "00008120-LARGE-CATALOGUE"

        extra_services =
          for i <- 1..80, into: %{} do
            name = "com.apple.coredevice.synthetic.service.#{i}"

            {name,
             %{
               "Entitlement" => "com.apple.private.CoreDevice.entitlement.#{i}",
               "Port" => Integer.to_string(50_000 + i),
               "Properties" => %{
                 "Features" => [
                   "com.apple.coredevice.feature.alpha.#{i}",
                   "com.apple.coredevice.feature.beta.#{i}",
                   String.duplicate("x", 150)
                 ],
                 "ServiceVersion" => 1,
                 "UsesRemoteXPC" => rem(i, 2) == 0
               }
             }}
          end

        base_services =
          Map.merge(extra_services, %{
            "com.apple.coredevice.appservice" => %{
              "Entitlement" => "com.apple.private.CoreDevice.canInstallCustomerContent",
              "Port" => "56004",
              "Properties" => %{
                "Features" => ["com.apple.coredevice.feature.listapps"],
                "ServiceVersion" => 1,
                "UsesRemoteXPC" => true
              }
            },
            "com.apple.instruments.dtservicehub" => %{
              "Port" => "49500",
              "Properties" => %{"version" => 3}
            }
          })

        catalogue_agent = start_supervised!({Agent, fn -> base_services end}, id: make_ref())

        rsd_handler = fn sock ->
          serve_mock_rsd(sock, fn s, client_handshake ->
            send(test_pid, {:mock_rsd_handshake, client_handshake})
            send_peer_info(s, build_peer_info(udid, Agent.get(catalogue_agent, & &1)))
          end)
        end

        {_mock, ep} = start_rsd_mock(tls, udid, rsd_handler, notify: test_pid)
        device = %Device{id: 1, udid: udid, connection_type: :usb}

        assert {:ok, rsd} = RSD.open(device, endpoint: ep, timeout: 10_000)
        assert inspect(rsd) == "#Cordial.RSD<open>"

        # Verify handshake carried client UUID and RemoteXPCVersionFlags.
        assert_receive {:mock_rsd_handshake, first_handshake}, 2_000
        assert first_handshake["MessageType"] == "Handshake"
        assert first_handshake["MessagingProtocolVersion"] == {:unsigned, 7}
        assert {:uuid, <<_::128>> = first_uuid} = first_handshake["UUID"]

        assert first_handshake["Properties"]["RemoteXPCVersionFlags"] ==
                 {:unsigned, 0x0100_0000_0000_0006}

        assert {:ok, info} = RSD.info(rsd)
        assert info["Properties"]["UniqueDeviceID"] == udid
        assert info["Properties"]["ProductVersion"] == "18.2"

        assert {:ok, services} = RSD.services(rsd)
        assert map_size(services) == 82

        assert %Service{
                 name: "com.apple.coredevice.appservice",
                 port: 56_004,
                 uses_remote_xpc?: true,
                 service_version: 1,
                 features: ["com.apple.coredevice.feature.listapps"]
               } = services["com.apple.coredevice.appservice"]

        assert %Service{
                 name: "com.apple.instruments.dtservicehub",
                 port: 49_500,
                 uses_remote_xpc?: false,
                 service_version: 3,
                 features: nil
               } = services["com.apple.instruments.dtservicehub"]

        # Repeated services/1 reads from cache without hitting the device again.
        assert {:ok, ^services} = RSD.services(rsd)
        refute_receive {:mock_rsd_handshake, _}, 50

        # Simulate DDI mount adding a new service, then refresh/2 over the SAME tunnel!
        Agent.update(catalogue_agent, fn svcs ->
          Map.put(svcs, "com.apple.coredevice.diagnosticsservice", %{
            "Port" => "57000",
            "Properties" => %{"UsesRemoteXPC" => true, "ServiceVersion" => 1}
          })
        end)

        assert {:ok, refreshed} = RSD.refresh(rsd, timeout: 10_000)
        assert_receive {:mock_rsd_handshake, second_handshake}, 2_000
        # Critical for iOS 27.2+: refresh MUST reuse the exact same peer UUID.
        assert second_handshake["UUID"] == {:uuid, first_uuid}
        assert %Service{port: 57_000} = refreshed["com.apple.coredevice.diagnosticsservice"]
        assert {:ok, ^refreshed} = RSD.services(rsd)

        # Reject unknown options on refresh/2 without touching the tunnel.
        err = assert_raise ArgumentError, fn -> RSD.refresh(rsd, bad_key: "secret-val") end
        refute err.message =~ "secret-val"

        # close/1 is idempotent and tears down tunnel + proxy channel.
        assert :ok == RSD.close(rsd)
        assert :ok == RSD.close(rsd)
        assert inspect(rsd) == "#Cordial.RSD<closed>"
        assert_receive {:proxy_closed, _}, 2_000
        assert {:error, %Error{reason: :closed}} = RSD.services(rsd)
        assert {:error, %Error{reason: :closed}} = RSD.info(rsd)
        assert {:error, %Error{reason: :closed}} = RSD.refresh(rsd)
      end

      test "stream 3 control data arriving between stream 1 fragments succeeds end-to-end", %{
        tls: tls
      } do
        udid = "00008120-E2E-STREAM-ISO"

        rsd_handler = fn sock ->
          serve_mock_rsd(sock, fn s, _client_handshake ->
            peer_info = build_peer_info(udid, %{"com.apple.test" => %{"Port" => "51001"}})
            {:ok, info_xpc} = XPC.encode_message(peer_info, 1, [])
            <<frag1::binary-size(20), frag2::binary>> = info_xpc
            {:ok, s3_ctrl} = XPC.encode_message(%{}, 5, [])

            :ok = :gen_tcp.send(s, HTTP2.encode_frame!(HTTP2.data_frame(1, frag1)))
            :ok = :gen_tcp.send(s, HTTP2.encode_frame!(HTTP2.data_frame(3, s3_ctrl)))
            :ok = :gen_tcp.send(s, HTTP2.encode_frame!(HTTP2.data_frame(1, frag2)))
            Process.sleep(50)
          end)
        end

        {_mock, ep} = start_rsd_mock(tls, udid, rsd_handler)

        assert {:ok, services} =
                 RSD.with_tunnel(udid, [endpoint: ep, timeout: 10_000], &RSD.services/1)

        assert %Service{port: 51_001} = services["com.apple.test"]
      end
    end

    describe "failed refresh, stalled refresh, and concurrent refresh/services/close" do
      test "preserves last good directory on failed or stalled refresh and recovers on next refresh",
           %{tls: tls} do
        udid = "00008120-REFRESH-PRESERVE"
        mode_agent = start_supervised!({Agent, fn -> :v1 end}, id: make_ref())

        rsd_handler = fn sock ->
          serve_mock_rsd(sock, fn s, _client_handshake ->
            case Agent.get(mode_agent, & &1) do
              :v1 ->
                send_peer_info(
                  s,
                  build_peer_info(udid, %{"com.apple.v1" => %{"Port" => "50001"}})
                )

              :goaway ->
                :ok = :gen_tcp.send(s, HTTP2.encode_frame!(HTTP2.goaway_frame(1, 0x2, "busy")))
                Process.sleep(50)

              :stall ->
                Process.sleep(10_000)

              :missing_services ->
                send_peer_info(s, %{"MessageType" => "Handshake", "Properties" => %{}})

              :v2 ->
                send_peer_info(
                  s,
                  build_peer_info(udid, %{"com.apple.v2" => %{"Port" => "50002"}})
                )
            end
          end)
        end

        {_mock, ep} = start_rsd_mock(tls, udid, rsd_handler)
        assert {:ok, rsd} = RSD.open(udid, endpoint: ep, timeout: 10_000)
        on_exit(fn -> RSD.close(rsd) end)

        assert {:ok, %{"com.apple.v1" => %Service{port: 50_001}} = v1} = RSD.services(rsd)

        # 1. GOAWAY during refresh fails and preserves v1.
        Agent.update(mode_agent, fn _ -> :goaway end)
        assert {:error, %Error{reason: :xpc_error, detail: {:goaway, _}}} = RSD.refresh(rsd)
        assert {:ok, ^v1} = RSD.services(rsd)

        # 2. Stalled refresh times out cleanly and preserves v1.
        Agent.update(mode_agent, fn _ -> :stall end)
        assert {:error, %Error{reason: :timeout}} = RSD.refresh(rsd, timeout: 250)
        assert {:ok, ^v1} = RSD.services(rsd)

        # 3. Missing Services catalogue returns :rsd_error and preserves v1.
        Agent.update(mode_agent, fn _ -> :missing_services end)

        assert {:error, %Error{reason: :rsd_error, detail: {:missing_services_catalogue, nil}}} =
                 RSD.refresh(rsd)

        assert {:ok, ^v1} = RSD.services(rsd)

        # 4. Subsequent healthy refresh succeeds over the same tunnel and updates to v2.
        Agent.update(mode_agent, fn _ -> :v2 end)
        assert {:ok, %{"com.apple.v2" => %Service{port: 50_002}} = v2} = RSD.refresh(rsd)
        assert {:ok, ^v2} = RSD.services(rsd)
      end

      test "serializes concurrent refreshes in FIFO order while keeping services/1 non-blocking and honoring per-caller timeouts",
           %{tls: tls} do
        test_pid = self()
        udid = "00008120-CONCURRENT-REFRESH"
        counter = start_supervised!({Agent, fn -> 0 end}, id: make_ref())

        rsd_handler = fn sock ->
          serve_mock_rsd(sock, fn s, _client_handshake ->
            n = Agent.get_and_update(counter, fn c -> {c + 1, c + 1} end)

            case n do
              1 ->
                send_peer_info(
                  s,
                  build_peer_info(udid, %{"com.apple.v1" => %{"Port" => "50001"}})
                )

              2 ->
                # Pause refresh #1 until the test releases it.
                send(test_pid, {:refresh1_in_flight, self()})

                receive do
                  :release_refresh1 -> :ok
                after
                  5_000 -> :ok
                end

                send_peer_info(
                  s,
                  build_peer_info(udid, %{"com.apple.v2" => %{"Port" => "50002"}})
                )

              3 ->
                send(test_pid, :refresh2_started)

                send_peer_info(
                  s,
                  build_peer_info(udid, %{"com.apple.v3" => %{"Port" => "50003"}})
                )
            end
          end)
        end

        {_mock, ep} = start_rsd_mock(tls, udid, rsd_handler)
        assert {:ok, rsd} = RSD.open(udid, endpoint: ep, timeout: 10_000)
        on_exit(fn -> RSD.close(rsd) end)

        assert {:ok, %{"com.apple.v1" => %Service{port: 50_001}} = v1} = RSD.services(rsd)

        # Start refresh 1 and wait until it is mid-handshake on the mock device.
        r1 = Task.async(fn -> RSD.refresh(rsd, timeout: 10_000) end)
        assert_receive {:refresh1_in_flight, r1_server_pid}, 5_000

        # services/1 and info/1 return the last good directory immediately while refresh 1 is blocked.
        assert {:ok, ^v1} = RSD.services(rsd)
        assert {:ok, %{"Properties" => %{"UniqueDeviceID" => ^udid}}} = RSD.info(rsd)

        # Start refresh 2 (long timeout) and refresh 3 (short timeout) while refresh 1 holds the lease.
        r2 = Task.async(fn -> RSD.refresh(rsd, timeout: 10_000) end)
        r3 = Task.async(fn -> RSD.refresh(rsd, timeout: 60) end)

        # Refresh 2 MUST NOT have started on the device while refresh 1 is still in flight.
        refute_receive :refresh2_started, 100

        # Refresh 3 times out waiting for the lease without affecting refresh 1 or 2.
        assert {:error, %Error{reason: :timeout}} = Task.await(r3, 2_000)

        # Release refresh 1 -> commits v2, then refresh 2 automatically runs and commits v3!
        send(r1_server_pid, :release_refresh1)
        assert {:ok, %{"com.apple.v2" => %Service{port: 50_002}}} = Task.await(r1, 5_000)
        assert_receive :refresh2_started, 5_000
        assert {:ok, %{"com.apple.v3" => %Service{port: 50_003}} = v3} = Task.await(r2, 5_000)
        assert {:ok, ^v3} = RSD.services(rsd)
      end

      test "unblocks queued refresh waiter when active refresher crashes", %{tls: tls} do
        test_pid = self()
        udid = "00008120-REFRESHER-CRASH"
        counter = start_supervised!({Agent, fn -> 0 end}, id: make_ref())

        rsd_handler = fn sock ->
          serve_mock_rsd(sock, fn s, _client_handshake ->
            n = Agent.get_and_update(counter, fn c -> {c + 1, c + 1} end)

            case n do
              1 ->
                send_peer_info(
                  s,
                  build_peer_info(udid, %{"com.apple.v1" => %{"Port" => "50001"}})
                )

              2 ->
                send(test_pid, :refresh1_stalled)
                Process.sleep(10_000)

              3 ->
                send_peer_info(
                  s,
                  build_peer_info(udid, %{"com.apple.v2" => %{"Port" => "50002"}})
                )
            end
          end)
        end

        {_mock, ep} = start_rsd_mock(tls, udid, rsd_handler)
        assert {:ok, rsd} = RSD.open(udid, endpoint: ep, timeout: 10_000)
        on_exit(fn -> RSD.close(rsd) end)

        holder = spawn(fn -> RSD.refresh(rsd, timeout: 10_000) end)
        assert_receive :refresh1_stalled, 5_000

        waiter = Task.async(fn -> RSD.refresh(rsd, timeout: 10_000) end)
        Process.sleep(30)

        # Brutally kill the holder -> lease releases via monitor and waiter succeeds!
        Process.exit(holder, :kill)
        assert {:ok, %{"com.apple.v2" => %Service{port: 50_002}}} = Task.await(waiter, 5_000)
      end

      test "close/1 during in-flight refresh unblocks active refresher and queued waiters with :closed",
           %{tls: tls} do
        test_pid = self()
        udid = "00008120-CLOSE-DURING-REFRESH"
        counter = start_supervised!({Agent, fn -> 0 end}, id: make_ref())

        rsd_handler = fn sock ->
          serve_mock_rsd(sock, fn s, _client_handshake ->
            n = Agent.get_and_update(counter, fn c -> {c + 1, c + 1} end)

            if n == 1 do
              send_peer_info(s, build_peer_info(udid, %{"com.apple.v1" => %{"Port" => "50001"}}))
            else
              send(test_pid, :refresh_stalled)
              Process.sleep(10_000)
            end
          end)
        end

        {_mock, ep} = start_rsd_mock(tls, udid, rsd_handler, notify: test_pid)
        assert {:ok, rsd} = RSD.open(udid, endpoint: ep, timeout: 10_000)

        active = Task.async(fn -> RSD.refresh(rsd, timeout: 10_000) end)
        assert_receive :refresh_stalled, 5_000
        queued = Task.async(fn -> RSD.refresh(rsd, timeout: 10_000) end)
        Process.sleep(30)

        assert :ok == RSD.close(rsd)
        assert {:error, %Error{reason: :closed}} = Task.await(active, 5_000)
        assert {:error, %Error{reason: :closed}} = Task.await(queued, 5_000)
        assert_receive {:proxy_closed, _}, 2_000
      end
    end

    describe "timeouts before and after SETTINGS" do
      test "times out before server SETTINGS and cleans up tunnel and proxy channel", %{tls: tls} do
        test_pid = self()
        udid = "00008120-PRE-SETTINGS-TO"

        stall_before_settings = fn sock ->
          send(test_pid, :accepted_before_settings)
          Process.sleep(10_000)
          _ = :gen_tcp.close(sock)
        end

        {_mock, ep} = start_rsd_mock(tls, udid, stall_before_settings, notify: test_pid)

        assert {:error, %Error{reason: :timeout}} =
                 RSD.open(udid, endpoint: ep, timeout: 2_500)

        assert_receive :accepted_before_settings, 2_000
        assert_receive {:proxy_closed, _}, 2_000
      end

      test "close/2 with 0ms timeout tears down immediately and stays idempotent", %{tls: tls} do
        test_pid = self()
        udid = "00008120-CLOSE-ZERO"

        rsd_handler = fn sock ->
          serve_mock_rsd(sock, fn s, _client_handshake ->
            send_peer_info(s, build_peer_info(udid, %{"com.apple.svc" => %{"Port" => "52010"}}))
          end)
        end

        {_mock, ep} = start_rsd_mock(tls, udid, rsd_handler, notify: test_pid)
        assert {:ok, rsd} = RSD.open(udid, endpoint: ep, timeout: 10_000)
        assert RSD.alive?(rsd)

        assert :ok == RSD.close(rsd, 0)
        refute RSD.alive?(rsd)
        assert :ok == RSD.close(rsd, 0)
        assert {:error, %Error{reason: :closed}} = RSD.services(rsd)
        assert_receive {:proxy_closed, _}, 2_000
      end

      test "times out after server SETTINGS before directory reply and bounds cleanup by the operation deadline",
           %{tls: tls} do
        test_pid = self()
        udid = "00008120-POST-SETTINGS-TO"

        stall_after_settings = fn sock ->
          serve_mock_rsd(sock, fn _s, _client_handshake ->
            send(test_pid, :stalled_after_settings)
            Process.sleep(10_000)
          end)
        end

        {_mock, ep} = start_rsd_mock(tls, udid, stall_after_settings, notify: test_pid)

        started_ms = System.monotonic_time(:millisecond)

        assert {:error, %Error{reason: :timeout}} =
                 RSD.open(udid, endpoint: ep, timeout: 2_500)

        elapsed_ms = System.monotonic_time(:millisecond) - started_ms

        # Cleanup on an expired deadline uses 0ms (immediate kill) instead of a fresh 1,000ms wait.
        assert elapsed_ms < 4_000

        assert_receive :stalled_after_settings, 2_000
        assert_receive {:proxy_closed, _}, 2_000
      end
    end

    describe "scoped with_tunnel, callback exceptions, borrowed Session, and route conflicts" do
      test "with_tunnel/2,3 cleans up on return, raise, throw, and exit, and skips callback on setup error",
           %{tls: tls} do
        test_pid = self()
        udid = "00008120-WITH-TUNNEL"

        rsd_handler = fn sock ->
          serve_mock_rsd(sock, fn s, _client_handshake ->
            send_peer_info(s, build_peer_info(udid, %{"com.apple.svc" => %{"Port" => "52000"}}))
          end)
        end

        {_mock, ep} = start_rsd_mock(tls, udid, rsd_handler, notify: test_pid)

        # Normal return (using discovered device with default options via with_tunnel/2)
        assert {:ok, %Device{} = discovered} = Cordial.device(udid, endpoint: ep)

        {result, escaped} =
          RSD.with_tunnel(discovered, fn rsd ->
            {:ok, svcs} = RSD.services(rsd)
            {svcs, rsd}
          end)

        assert %Service{port: 52_000} = result["com.apple.svc"]
        assert_receive {:proxy_closed, _}, 2_000
        assert {:error, %Error{reason: :closed}} = RSD.services(escaped)

        # Raise inside callback
        assert_raise RuntimeError, "boom", fn ->
          RSD.with_tunnel(udid, [endpoint: ep], fn _rsd -> raise "boom" end)
        end

        assert_receive {:proxy_closed, _}, 2_000

        # Throw inside callback
        assert :thrown_val ==
                 catch_throw(
                   RSD.with_tunnel(udid, [endpoint: ep], fn _rsd -> throw(:thrown_val) end)
                 )

        assert_receive {:proxy_closed, _}, 2_000

        # Exit inside callback
        assert :exited_val ==
                 catch_exit(
                   RSD.with_tunnel(udid, [endpoint: ep], fn _rsd -> exit(:exited_val) end)
                 )

        assert_receive {:proxy_closed, _}, 2_000

        # Setup error skips callback
        assert {:error, %Error{reason: :device_not_found}} =
                 RSD.with_tunnel("NO-SUCH-UDID", [endpoint: ep], fn _rsd ->
                   flunk("callback must not run on setup error")
                 end)
      end

      test "supports repeated opens on one borrowed Session and rejects route conflicts and Conn",
           %{tls: tls} do
        test_pid = self()
        udid = "00008120-BORROWED-SESS"

        rsd_handler = fn sock ->
          serve_mock_rsd(sock, fn s, _client_handshake ->
            send_peer_info(s, build_peer_info(udid, %{"com.apple.svc" => %{"Port" => "53000"}}))
          end)
        end

        {_mock, ep} = start_rsd_mock(tls, udid, rsd_handler, notify: test_pid)

        assert {:ok, conn} = Lockdown.connect(udid, endpoint: ep)
        assert {:error, %Error{reason: :not_authenticated}} = RSD.open(conn)

        assert {:ok, session} = Lockdown.start_session(conn)
        on_exit(fn -> Lockdown.close(session) end)

        # Route conflicts and ephemeral-only options raise before I/O.
        assert_raise ArgumentError, fn ->
          RSD.open(session, endpoint: {:local, "/tmp/wrong-usbmuxd.sock"})
        end

        assert_raise ArgumentError, fn -> RSD.open(session, host_id: "x") end
        assert_raise ArgumentError, fn -> RSD.open(session, system_buid: "x") end
        assert_raise ArgumentError, fn -> RSD.open(session, max_frame_size: 4096) end

        # First open via borrowed session
        assert {:ok, svcs1} =
                 RSD.with_tunnel(session, [pair_record: tls.pair_record], &RSD.services/1)

        assert %Service{port: 53_000} = svcs1["com.apple.svc"]
        assert_receive {:proxy_closed, _}, 2_000
        assert {:ok, "Mock iPhone"} = Lockdown.get_value(session, key: "DeviceName")

        # Second open via the exact same borrowed session
        assert {:ok, rsd2} = RSD.open(session, timeout: 10_000)
        assert {:ok, %{"com.apple.svc" => %Service{port: 53_000}}} = RSD.services(rsd2)
        assert :ok == RSD.close(rsd2)
        assert_receive {:proxy_closed, _}, 2_000
        assert {:ok, "Mock iPhone"} = Lockdown.get_value(session, key: "DeviceName")
      end
    end

    describe "owner death during/after opening, ownership transfer, and device unplug" do
      test "reaps tunnel, stack, and proxy channel when owner dies during initial discovery", %{
        tls: tls
      } do
        test_pid = self()
        udid = "00008120-DIE-DURING-OPEN"

        stalled_rsd = fn sock ->
          serve_mock_rsd(sock, fn _s, _client_handshake ->
            send(test_pid, :rsd_discovery_stalled)
            Process.sleep(10_000)
          end)
        end

        {_mock, ep} = start_rsd_mock(tls, udid, stalled_rsd, notify: test_pid)

        opener =
          spawn(fn ->
            RSD.open(udid, endpoint: ep, timeout: 10_000)
          end)

        assert_receive :rsd_discovery_stalled, 5_000
        Process.exit(opener, :kill)

        assert_receive {:proxy_closed, _}, 2_000
      end

      test "reaps tunnel, stack, and proxy channel when owner dies after open/2 returns", %{
        tls: tls
      } do
        test_pid = self()
        udid = "00008120-DIE-AFTER-OPEN"

        rsd_handler = fn sock ->
          serve_mock_rsd(sock, fn s, _client_handshake ->
            send_peer_info(s, build_peer_info(udid, %{"com.apple.svc" => %{"Port" => "54000"}}))
          end)
        end

        {_mock, ep} = start_rsd_mock(tls, udid, rsd_handler, notify: test_pid)

        owner =
          spawn(fn ->
            {:ok, rsd} = RSD.open(udid, endpoint: ep, timeout: 10_000)
            send(test_pid, {:opened, rsd})

            receive do
              :die -> :ok
            end
          end)

        assert_receive {:opened, rsd}, 5_000
        assert {:ok, %{"com.apple.svc" => %Service{port: 54_000}}} = RSD.services(rsd)

        send(owner, :die)
        assert_receive {:proxy_closed, _}, 2_000
        assert {:error, %Error{reason: :closed}} = RSD.services(rsd)
      end

      test "controlling_process/2 transfers lifetime and device unplug tears down cleanly", %{
        tls: tls
      } do
        test_pid = self()
        udid = "00008120-TRANSFER-UNPLUG"

        rsd_handler = fn sock ->
          serve_mock_rsd(sock, fn s, _client_handshake ->
            send_peer_info(s, build_peer_info(udid, %{"com.apple.svc" => %{"Port" => "54001"}}))
          end)
        end

        {_mock, ep} = start_rsd_mock(tls, udid, rsd_handler, notify: test_pid)

        owner1 =
          spawn(fn ->
            {:ok, rsd} = RSD.open(udid, endpoint: ep, timeout: 10_000)
            send(test_pid, {:opened, rsd})

            receive do
              {:transfer, new_owner} ->
                res = RSD.controlling_process(rsd, new_owner)
                send(test_pid, {:transferred, res})
            end
          end)

        assert_receive {:proxy_started, proxy_pid, _device_stack}, 5_000
        assert_receive {:opened, rsd}, 5_000

        # Non-owner cannot transfer
        assert {:error, %Error{reason: :invalid_state, detail: :not_owner}} =
                 RSD.controlling_process(rsd, self())

        owner1_mon = Process.monitor(owner1)
        send(owner1, {:transfer, self()})
        assert_receive {:transferred, :ok}, 2_000
        assert_receive {:DOWN, ^owner1_mon, :process, ^owner1, :normal}, 2_000

        # Still alive after original owner exited!
        assert {:ok, %{"com.apple.svc" => %Service{port: 54_001}}} = RSD.services(rsd)

        # Now simulate device unplug
        send(proxy_pid, :force_close)
        assert_receive {:proxy_closed, _}, 2_000
        assert eventually_closed?(rsd, 100)
      end

      defp eventually_closed?(_rsd, 0), do: false

      defp eventually_closed?(rsd, attempts) do
        case RSD.services(rsd) do
          {:error, %Error{reason: :closed}} ->
            true

          _other ->
            Process.sleep(10)
            eventually_closed?(rsd, attempts - 1)
        end
      end
    end
  else
    describe "optional :smolnet absent" do
      test "validates options, endpoints, and routes before returning :smolnet_unavailable without hitting usbmuxd" do
        device = %Device{id: 1, udid: "UDID-NO-SMOLNET-RSD", connection_type: :usb}
        missing_ep = {:local, "/tmp/nonexistent-cordial-rsd-usbmuxd.sock"}

        assert {:error, %Error{reason: :tunnel_error, detail: :smolnet_unavailable}} =
                 RSD.open(device, endpoint: missing_ep)

        assert {:error, %Error{reason: :tunnel_error, detail: :smolnet_unavailable}} =
                 RSD.open("UDID-NO-SMOLNET-RSD", endpoint: missing_ep)

        assert {:error, %Error{reason: :tunnel_error, detail: :smolnet_unavailable}} =
                 RSD.with_tunnel(device, [endpoint: missing_ep], fn _rsd ->
                   flunk("callback must not run when :smolnet is unavailable")
                 end)
      end
    end
  end
end
