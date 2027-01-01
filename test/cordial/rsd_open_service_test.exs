defmodule Cordial.RSDOpenServiceTest do
  use ExUnit.Case, async: true

  @compile {:no_warn_undefined, [SmolNet]}

  alias Cordial.{Error, RSD}
  alias Cordial.Transport.SmolNet, as: SmolNetTransport

  describe "argument, option, and error validation (with or without :smolnet)" do
    test "rejects invalid handles, service names, callbacks, and options without echoing values" do
      secret = "super-secret-rsd-service-val-4242"

      assert_raise ArgumentError, fn -> RSD.open_service(:not_a_handle, "com.apple.test") end

      assert_raise ArgumentError, fn ->
        RSD.with_service(:not_a_handle, "com.apple.test", fn _ch -> :ok end)
      end

      assert_raise FunctionClauseError, fn ->
        RSD.with_service(:not_a_handle, "com.apple.test", :not_a_fun)
      end

      assert_raise FunctionClauseError, fn ->
        RSD.with_service(:not_a_handle, "com.apple.test", [], :not_a_fun)
      end

      assert Exception.message(Error.new(:service_not_found)) == "service not found"

      assert Exception.message(Error.new(:service_not_found, "com.apple.x")) =~
               "service not found"

      assert Exception.message(Error.new(:unsupported_service)) == "unsupported service"

      assert Exception.message(Error.new(:unsupported_service, {:remote_xpc, "com.apple.x"})) =~
               "unsupported service"

      # Ensure error formatting never includes unrelated secrets.
      err = assert_raise ArgumentError, fn -> RSD.open_service(secret, "com.apple.test") end
      refute err.message =~ secret
    end
  end

  if SmolNetTransport.available?() do
    alias Cordial.{AFC, Channel}
    alias Cordial.AFC.FileInfo
    alias Cordial.RSD.{Service, Tunnel}
    alias Cordial.Test.{MockCoreDeviceProxy, MockUsbmuxd}
    alias Cordial.Wire.{AFCFrame, HTTP2, LengthFrame, XPC}

    setup_all do
      {:ok, tls: MockUsbmuxd.tls_materials()}
    end

    defp start_rsd_mock(tls, udid, services_fun, extra_services, proxy_opts \\ []) do
      port = 55_000 + :rand.uniform(7_000)

      rsd_handler = fn sock ->
        serve_mock_rsd(sock, fn s, _client_handshake ->
          send_peer_info(s, build_peer_info(udid, services_fun.()))
        end)
      end

      merged_proxy_opts =
        proxy_opts
        |> Keyword.put(:server_handler, rsd_handler)
        |> Keyword.put(:extra_services, extra_services)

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

    defp serve_mock_rsd(sock, reply_fun) do
      preface = HTTP2.preface()

      try do
        :ok =
          :gen_tcp.send(
            sock,
            HTTP2.encode_frame!(
              HTTP2.settings_frame(max_frame_size: 16_384, initial_window_size: 1_048_576)
            )
          )

        with {:ok, ^preface} <- :gen_tcp.recv(sock, byte_size(preface), 5_000),
             {:ok, client_handshake} <- recv_client_rsd_handshake(sock, <<>>, <<>>, <<>>) do
          reply_fun.(sock, client_handshake)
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
            Enum.reduce(frames, {xpc1, xpc3}, &process_handshake_frame(sock, &1, &2))

          case extract_non_empty_xpc(next_xpc1) do
            {:found, dict} -> {:ok, dict}
            {:more, rem1} -> recv_client_rsd_handshake(sock, next_h2, rem1, next_xpc3)
          end

        {:error, reason} ->
          {:error, reason}
      end
    end

    defp process_handshake_frame(sock, %{type: :settings} = frame, acc) do
      unless HTTP2.ack?(frame) do
        _ = :gen_tcp.send(sock, HTTP2.encode_frame!(HTTP2.settings_ack_frame()))
      end

      acc
    end

    defp process_handshake_frame(_sock, %{type: :data, stream_id: 1, payload: data}, {b1, b3}) do
      {<<b1::binary, data::binary>>, b3}
    end

    defp process_handshake_frame(_sock, %{type: :data, stream_id: 3, payload: data}, {b1, b3}) do
      {b1, <<b3::binary, data::binary>>}
    end

    defp process_handshake_frame(_sock, _other, acc), do: acc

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
      :ok = :gen_tcp.send(sock, HTTP2.encode_frame!(HTTP2.data_frame(1, xpc_reply)))
      Process.sleep(50)
    end

    defp build_peer_info(udid, services) do
      %{
        "MessageType" => "Handshake",
        "MessagingProtocolVersion" => {:unsigned, 7},
        "Properties" => %{
          "UniqueDeviceID" => udid,
          "ProductVersion" => "18.2"
        },
        "Services" => services
      }
    end

    # Mock lockdown shim (`*.shim.remote`) + AFC server running inside the device SmolNet stack.
    defp afc_shim_handler(fs, notify_pid \\ nil) do
      fn sock ->
        with {:ok, checkin_req} <- recv_plist(sock),
             :ok <- maybe_notify(notify_pid, {:rsd_checkin, checkin_req}),
             :ok <- send_plist(sock, %{"Request" => "RSDCheckin"}),
             :ok <- send_plist(sock, %{"Request" => "StartService"}) do
          serve_afc_tcp(sock, fs, %{next_handle: 1, handles: %{}}, notify_pid)
        end
      end
    end

    defp maybe_notify(nil, _msg), do: :ok

    defp maybe_notify(pid, msg) do
      send(pid, msg)
      :ok
    end

    defp default_fs do
      %{
        dirs: %{"/" => [".", "..", "DCIM", "hello.txt"]},
        info: %{
          "/DCIM" => %{"st_ifmt" => "S_IFDIR", "st_size" => "64", "st_nlink" => "2"},
          "/hello.txt" => %{
            "st_ifmt" => "S_IFREG",
            "st_size" => "17",
            "st_blocks" => "8",
            "st_nlink" => "1"
          }
        },
        files: %{"/hello.txt" => "hello via rsd afc"}
      }
    end

    defp recv_plist(sock) do
      with {:ok, <<len::unsigned-big-32>>} <- :gen_tcp.recv(sock, 4, 5_000),
           {:ok, body} <- :gen_tcp.recv(sock, len, 5_000) do
        LengthFrame.decode_raw_plist(body)
      end
    end

    defp send_plist(sock, map) do
      {:ok, frame} = LengthFrame.encode_plist(map)
      :gen_tcp.send(sock, frame)
    end

    defp serve_afc_tcp(sock, fs, state, notify_pid) do
      header_size = AFCFrame.header_size()

      with {:ok, hdr_bytes} <- :gen_tcp.recv(sock, header_size, 5_000),
           {:ok, header} <- AFCFrame.decode_header(hdr_bytes),
           {:ok, body} <- recv_exact_tcp(sock, header.entire_length - header_size),
           {:ok, req} <- AFCFrame.decode_body(header, body) do
        if notify_pid, do: send(notify_pid, {:rsd_afc_op, req.operation, req.packet_num})
        {reply_wire, next_state} = handle_afc_req(req, fs, state)
        :ok = :gen_tcp.send(sock, reply_wire)
        serve_afc_tcp(sock, fs, next_state, notify_pid)
      else
        _ -> :ok
      end
    end

    defp recv_exact_tcp(_sock, 0), do: {:ok, <<>>}
    defp recv_exact_tcp(sock, len), do: :gen_tcp.recv(sock, len, 5_000)

    defp handle_afc_req(
           %AFCFrame{operation: 0x03, packet_num: pkt, header_payload: path_z},
           fs,
           state
         ) do
      path = String.trim_trailing(path_z, <<0>>)

      case Map.fetch(fs.dirs, path) do
        {:ok, entries} ->
          payload = Enum.map_join(entries, "", &(&1 <> <<0>>))
          {:ok, wire} = AFCFrame.encode_raw(AFCFrame.op_data(), pkt, <<>>, payload)
          {wire, state}

        :error ->
          {:ok, wire} =
            AFCFrame.encode_raw(AFCFrame.op_status(), pkt, <<8::unsigned-little-64>>, <<>>)

          {wire, state}
      end
    end

    defp handle_afc_req(
           %AFCFrame{operation: 0x0A, packet_num: pkt, header_payload: path_z},
           fs,
           state
         ) do
      path = String.trim_trailing(path_z, <<0>>)

      case Map.fetch(fs.info, path) do
        {:ok, kv} ->
          payload = Enum.map_join(kv, "", fn {k, v} -> k <> <<0>> <> v <> <<0>> end)
          {:ok, wire} = AFCFrame.encode_raw(AFCFrame.op_data(), pkt, <<>>, payload)
          {wire, state}

        :error ->
          {:ok, wire} =
            AFCFrame.encode_raw(AFCFrame.op_status(), pkt, <<8::unsigned-little-64>>, <<>>)

          {wire, state}
      end
    end

    defp handle_afc_req(
           %AFCFrame{
             operation: 0x0D,
             packet_num: pkt,
             header_payload: <<1::unsigned-little-64, path_z::binary>>
           },
           fs,
           state
         ) do
      path = String.trim_trailing(path_z, <<0>>)

      case Map.fetch(fs.files, path) do
        {:ok, content} ->
          handle = state.next_handle

          next_state = %{
            state
            | next_handle: handle + 1,
              handles: Map.put(state.handles, handle, {content, 0})
          }

          {:ok, wire} =
            AFCFrame.encode_raw(
              AFCFrame.op_file_open_res(),
              pkt,
              <<handle::unsigned-little-64>>,
              <<>>
            )

          {wire, next_state}

        :error ->
          {:ok, wire} =
            AFCFrame.encode_raw(AFCFrame.op_status(), pkt, <<8::unsigned-little-64>>, <<>>)

          {wire, state}
      end
    end

    defp handle_afc_req(
           %AFCFrame{
             operation: 0x0F,
             packet_num: pkt,
             header_payload: <<handle::unsigned-little-64, size::unsigned-little-64>>
           },
           _fs,
           state
         ) do
      case Map.fetch(state.handles, handle) do
        {:ok, {content, offset}} when offset >= byte_size(content) ->
          {:ok, wire} = AFCFrame.encode_raw(AFCFrame.op_data(), pkt, <<>>, <<>>)
          {wire, state}

        {:ok, {content, offset}} ->
          take = min(size, byte_size(content) - offset)
          chunk = binary_part(content, offset, take)
          next_handles = Map.put(state.handles, handle, {content, offset + take})
          {:ok, wire} = AFCFrame.encode_raw(AFCFrame.op_data(), pkt, <<>>, chunk)
          {wire, %{state | handles: next_handles}}

        :error ->
          {:ok, wire} =
            AFCFrame.encode_raw(AFCFrame.op_status(), pkt, <<7::unsigned-little-64>>, <<>>)

          {wire, state}
      end
    end

    defp handle_afc_req(
           %AFCFrame{
             operation: 0x14,
             packet_num: pkt,
             header_payload: <<handle::unsigned-little-64>>
           },
           _fs,
           state
         ) do
      {:ok, wire} =
        AFCFrame.encode_raw(AFCFrame.op_status(), pkt, <<0::unsigned-little-64>>, <<>>)

      {wire, %{state | handles: Map.delete(state.handles, handle)}}
    end

    defp echo_tcp_handler(sock) do
      case :gen_tcp.recv(sock, 0, 5_000) do
        {:ok, data} ->
          case :gen_tcp.send(sock, data) do
            :ok -> echo_tcp_handler(sock)
            {:error, _} -> :ok
          end

        {:error, _} ->
          :ok
      end
    end

    defp banner_tcp_handler(banner) do
      fn sock ->
        _ = :gen_tcp.send(sock, banner)
        echo_tcp_handler(sock)
      end
    end

    describe "end-to-end high-level client (AFC over advertised RSD shim service)" do
      test "opens com.apple.afc.shim.remote, completes RSDCheckin, and runs AFC list_dir, stat, and read_file over two SmolNet stacks",
           %{tls: tls} do
        test_pid = self()
        udid = "00008120-RSD-AFC-E2E"
        afc_port = 56_100

        services = %{
          "com.apple.afc.shim.remote" => %{
            "Port" => Integer.to_string(afc_port),
            "Properties" => %{
              "UsesRemoteXPC" => false,
              "EncryptSocketData" => false,
              "ServiceVersion" => 1
            }
          }
        }

        {_mock, ep} =
          start_rsd_mock(
            tls,
            udid,
            fn -> services end,
            %{afc_port => afc_shim_handler(default_fs(), test_pid)},
            notify: test_pid
          )

        result =
          RSD.with_tunnel(udid, [endpoint: ep, timeout: 10_000], fn rsd ->
            RSD.with_service(rsd, "com.apple.afc.shim.remote", [timeout: 10_000], fn channel ->
              refute channel.ssl?
              afc = AFC.from_channel(channel)

              with {:ok, entries} <- AFC.list_dir(afc, "/"),
                   {:ok, dcim_info} <- AFC.stat(afc, "/DCIM"),
                   {:ok, file_info} <- AFC.stat(afc, "/hello.txt"),
                   {:ok, bytes} <- AFC.read_file(afc, "/hello.txt", max_bytes: 65_536),
                   {:error, %Error{reason: :afc_error, detail: :object_not_found}} <-
                     AFC.stat(afc, "/missing.txt"),
                   {:ok, after_err_entries} <- AFC.list_dir(afc, "/") do
                {:ok,
                 %{
                   entries: entries,
                   dcim: dcim_info,
                   file: file_info,
                   bytes: bytes,
                   after_err_entries: after_err_entries
                 }}
              end
            end)
          end)

        assert {:ok,
                %{
                  entries: ["DCIM", "hello.txt"],
                  dcim: %FileInfo{type: :directory, size: 64},
                  file: %FileInfo{type: :regular, size: 17},
                  bytes: "hello via rsd afc",
                  after_err_entries: ["DCIM", "hello.txt"]
                }} = result

        assert_receive {:rsd_checkin,
                        %{
                          "Label" => "Cordial",
                          "ProtocolVersion" => "2",
                          "Request" => "RSDCheckin"
                        }},
                       2_000

        assert_receive {:proxy_closed, _}, 2_000
      end
    end

    describe "protocol and encryption mode enforcement" do
      test "explicitly rejects RemoteXPC, encryption/TLS flags, and unsupported transports/protocols before connecting",
           %{tls: tls} do
        test_pid = self()
        udid = "00008120-RSD-MODE-POLICY"
        trap_port = 56_150

        trap_handler = fn _sock ->
          send(test_pid, :unexpected_tcp_connect)
        end

        services = %{
          "com.apple.remote_xpc.props" => %{
            "Port" => Integer.to_string(trap_port),
            "Properties" => %{"UsesRemoteXPC" => true}
          },
          "com.apple.remote_xpc.top" => %{
            "Port" => Integer.to_string(trap_port),
            "UsesRemoteXPC" => true
          },
          "com.apple.remote_xpc.nonbool" => %{
            "Port" => Integer.to_string(trap_port),
            "Properties" => %{"UsesRemoteXPC" => 1}
          },
          "com.apple.enc.socket_data" => %{
            "Port" => Integer.to_string(trap_port),
            "Properties" => %{"EncryptSocketData" => true}
          },
          "com.apple.enc.enable_ssl" => %{
            "Port" => Integer.to_string(trap_port),
            "Properties" => %{"EnableServiceSSL" => true}
          },
          "com.apple.enc.requires_enc" => %{
            "Port" => Integer.to_string(trap_port),
            "RequiresEncryption" => true
          },
          "com.apple.enc.nonbool" => %{
            "Port" => Integer.to_string(trap_port),
            "Properties" => %{"EncryptSocketData" => "tls"}
          },
          "com.apple.transport.quic" => %{
            "Port" => Integer.to_string(trap_port),
            "Properties" => %{"Transport" => "QUIC"}
          },
          "com.apple.protocol.http2" => %{
            "Port" => Integer.to_string(trap_port),
            "Properties" => %{"Protocol" => "HTTP2"}
          },
          "com.apple.requires_pairing" => %{
            "Port" => Integer.to_string(trap_port),
            "Properties" => %{"RequiresPairing" => true}
          },
          "com.apple.allowed.raw" => %{
            "Port" => "56151",
            "Properties" => %{
              "UsesRemoteXPC" => false,
              "EncryptSocketData" => false,
              "EnableServiceSSL" => false,
              "Transport" => "TCP",
              "Protocol" => "raw"
            }
          }
        }

        {_mock, ep} =
          start_rsd_mock(
            tls,
            udid,
            fn -> services end,
            %{trap_port => trap_handler, 56_151 => &echo_tcp_handler/1}
          )

        assert {:ok, rsd} = RSD.open(udid, endpoint: ep, timeout: 10_000)
        on_exit(fn -> RSD.close(rsd) end)

        assert {:error,
                %Error{
                  reason: :unsupported_service,
                  detail: {:remote_xpc, "com.apple.remote_xpc.props"}
                }} = RSD.open_service(rsd, "com.apple.remote_xpc.props", timeout: 10_000)

        assert {:error,
                %Error{
                  reason: :unsupported_service,
                  detail: {:remote_xpc, "com.apple.remote_xpc.top"}
                }} = RSD.open_service(rsd, "com.apple.remote_xpc.top", timeout: 10_000)

        assert {:error,
                %Error{
                  reason: :unsupported_service,
                  detail: {:unsupported_property, "com.apple.remote_xpc.nonbool", "UsesRemoteXPC"}
                }} = RSD.open_service(rsd, "com.apple.remote_xpc.nonbool", timeout: 10_000)

        assert {:error,
                %Error{
                  reason: :unsupported_service,
                  detail: {:encryption_required, "com.apple.enc.socket_data", "EncryptSocketData"}
                }} = RSD.open_service(rsd, "com.apple.enc.socket_data", timeout: 10_000)

        assert {:error,
                %Error{
                  reason: :unsupported_service,
                  detail: {:encryption_required, "com.apple.enc.enable_ssl", "EnableServiceSSL"}
                }} = RSD.open_service(rsd, "com.apple.enc.enable_ssl", timeout: 10_000)

        assert {:error,
                %Error{
                  reason: :unsupported_service,
                  detail:
                    {:encryption_required, "com.apple.enc.requires_enc", "RequiresEncryption"}
                }} = RSD.open_service(rsd, "com.apple.enc.requires_enc", timeout: 10_000)

        assert {:error,
                %Error{
                  reason: :unsupported_service,
                  detail: {:encryption_required, "com.apple.enc.nonbool", "EncryptSocketData"}
                }} = RSD.open_service(rsd, "com.apple.enc.nonbool", timeout: 10_000)

        assert {:error,
                %Error{
                  reason: :unsupported_service,
                  detail: {:unsupported_transport, "com.apple.transport.quic", "Transport"}
                }} = RSD.open_service(rsd, "com.apple.transport.quic", timeout: 10_000)

        assert {:error,
                %Error{
                  reason: :unsupported_service,
                  detail: {:unsupported_protocol, "com.apple.protocol.http2", "Protocol"}
                }} = RSD.open_service(rsd, "com.apple.protocol.http2", timeout: 10_000)

        assert {:error,
                %Error{
                  reason: :unsupported_service,
                  detail:
                    {:unsupported_negotiation, "com.apple.requires_pairing", "RequiresPairing"}
                }} = RSD.open_service(rsd, "com.apple.requires_pairing", timeout: 10_000)

        refute_receive :unexpected_tcp_connect, 100

        # Explicitly false encryption/RemoteXPC + TCP/raw succeeds.
        assert {:ok, "ping"} =
                 RSD.with_service(rsd, "com.apple.allowed.raw", [timeout: 10_000], fn ch ->
                   :ok = Channel.send(ch, "ping", 5_000)
                   Channel.recv(ch, 4, 5_000)
                 end)
      end

      test "rejects RSDCheckin error, handshake-time EnableServiceSSL, malformed reply, and timeout",
           %{tls: tls} do
        udid = "00008120-RSD-CHECKIN-ERR"

        error_shim = fn sock ->
          {:ok, _req} = recv_plist(sock)
          :ok = send_plist(sock, %{"Request" => "RSDCheckin", "Error" => "InvalidService"})
        end

        non_string_checkin_error_shim = fn sock ->
          {:ok, _req} = recv_plist(sock)
          :ok = send_plist(sock, %{"Request" => "RSDCheckin", "Error" => 1})
        end

        start_service_string_error_shim = fn sock ->
          {:ok, _req} = recv_plist(sock)
          :ok = send_plist(sock, %{"Request" => "RSDCheckin"})
          :ok = send_plist(sock, %{"Request" => "StartService", "Error" => "ServiceDenied"})
        end

        start_service_non_string_error_shim = fn sock ->
          {:ok, _req} = recv_plist(sock)
          :ok = send_plist(sock, %{"Request" => "RSDCheckin"})
          :ok = send_plist(sock, %{"Request" => "StartService", "Error" => 42})
        end

        ssl_shim = fn sock ->
          {:ok, _req} = recv_plist(sock)
          :ok = send_plist(sock, %{"Request" => "RSDCheckin", "EnableServiceSSL" => true})
        end

        bad_reply_shim = fn sock ->
          {:ok, _req} = recv_plist(sock)
          :ok = send_plist(sock, %{"Request" => "RSDCheckin"})
          :ok = send_plist(sock, %{"Request" => "Unexpected"})
        end

        stall_shim = fn sock ->
          {:ok, _req} = recv_plist(sock)
          Process.sleep(10_000)
        end

        services = %{
          "com.apple.err.shim.remote" => %{"Port" => "56160"},
          "com.apple.ssl.shim.remote" => %{"Port" => "56161"},
          "com.apple.bad.shim.remote" => %{"Port" => "56162"},
          "com.apple.stall.shim.remote" => %{"Port" => "56163"},
          "com.apple.err_num.shim.remote" => %{"Port" => "56164"},
          "com.apple.start_err_str.shim.remote" => %{"Port" => "56165"},
          "com.apple.start_err_num.shim.remote" => %{"Port" => "56166"}
        }

        {_mock, ep} =
          start_rsd_mock(tls, udid, fn -> services end, %{
            56_160 => error_shim,
            56_161 => ssl_shim,
            56_162 => bad_reply_shim,
            56_163 => stall_shim,
            56_164 => non_string_checkin_error_shim,
            56_165 => start_service_string_error_shim,
            56_166 => start_service_non_string_error_shim
          })

        assert {:ok, rsd} = RSD.open(udid, endpoint: ep, timeout: 10_000)
        on_exit(fn -> RSD.close(rsd) end)

        assert {:error, %Error{reason: :rsd_error, detail: {:checkin_failed, "InvalidService"}}} =
                 RSD.open_service(rsd, "com.apple.err.shim.remote", timeout: 10_000)

        assert {:error, %Error{reason: :rsd_error, detail: {:checkin_failed, 1}}} =
                 RSD.open_service(rsd, "com.apple.err_num.shim.remote", timeout: 10_000)

        assert {:error, %Error{reason: :rsd_error, detail: {:checkin_failed, "ServiceDenied"}}} =
                 RSD.open_service(rsd, "com.apple.start_err_str.shim.remote", timeout: 10_000)

        assert {:error, %Error{reason: :rsd_error, detail: {:checkin_failed, 42}}} =
                 RSD.open_service(rsd, "com.apple.start_err_num.shim.remote", timeout: 10_000)

        assert {:error,
                %Error{
                  reason: :unsupported_service,
                  detail: {:encryption_required, "com.apple.ssl.shim.remote", "EnableServiceSSL"}
                }} = RSD.open_service(rsd, "com.apple.ssl.shim.remote", timeout: 10_000)

        assert {:error, %Error{reason: :invalid_frame, detail: :unexpected_rsd_checkin_reply}} =
                 RSD.open_service(rsd, "com.apple.bad.shim.remote", timeout: 10_000)

        assert {:error, %Error{reason: :timeout}} =
                 RSD.open_service(rsd, "com.apple.stall.shim.remote", timeout: 2_000)
      end
    end

    describe "ownership, closing service without closing tunnel, and teardown with live channels" do
      test "transfers channel ownership via controlling_process/2 and keeps tunnel alive when service closes",
           %{tls: tls} do
        test_pid = self()
        udid = "00008120-RSD-OWNERSHIP"

        services = %{
          "com.apple.raw.echo" => %{"Port" => "56200"}
        }

        {_mock, ep} =
          start_rsd_mock(
            tls,
            udid,
            fn -> services end,
            %{56_200 => &echo_tcp_handler/1},
            notify: test_pid
          )

        assert {:ok, rsd} = RSD.open(udid, endpoint: ep, timeout: 10_000)
        on_exit(fn -> RSD.close(rsd) end)

        assert_receive {:proxy_started, _proxy_pid, _device_stack}, 5_000

        # Open service in a short-lived helper process, hand channel to test_pid, let opener exit.
        opener =
          spawn(fn ->
            {:ok, ch} = RSD.open_service(rsd, "com.apple.raw.echo", timeout: 10_000)
            :ok = Channel.controlling_process(ch, test_pid)
            send(test_pid, {:transferred_channel, ch})
          end)

        opener_mon = Process.monitor(opener)
        assert_receive {:transferred_channel, ch}, 5_000
        assert_receive {:DOWN, ^opener_mon, :process, ^opener, :normal}, 2_000

        # New owner can use passive send/recv AND active: :once delivery.
        assert :ok == Channel.send(ch, "hello-owner", 5_000)
        assert {:ok, "hello-owner"} = Channel.recv(ch, 11, 5_000)

        assert :ok == Channel.setopts(ch, active: :once)
        assert :ok == Channel.send(ch, "active-msg", 5_000)

        assert_receive {:tcp, _, _} = msg, 5_000
        assert {:data, "active-msg"} = Channel.handle_msg(ch, msg)

        # Closing the service channel MUST NOT close the RSD tunnel.
        assert :ok == Channel.close(ch)
        assert RSD.alive?(rsd)
        refute_receive {:proxy_closed, _}, 100

        # Tunnel stays usable for further service opens (including raise/throw/exit inside with_service)
        # and directory refreshes.
        assert_raise RuntimeError, "callback boom", fn ->
          RSD.with_service(rsd, "com.apple.raw.echo", [timeout: 10_000], fn _ch ->
            raise "callback boom"
          end)
        end

        assert RSD.alive?(rsd)
        assert {:ok, %{"com.apple.raw.echo" => %Service{port: 56_200}}} = RSD.refresh(rsd)

        assert {:ok, "still-alive"} =
                 RSD.with_service(rsd, "com.apple.raw.echo", [timeout: 10_000], fn ch2 ->
                   :ok = Channel.send(ch2, "still-alive", 5_000)
                   Channel.recv(ch2, 11, 5_000)
                 end)
      end

      test "closing tunnel, exiting with_tunnel, or killing tunnel owner closes live service channels",
           %{tls: tls} do
        test_pid = self()
        udid = "00008120-RSD-TEARDOWN-LIVE"

        services = %{
          "com.apple.raw.echo" => %{"Port" => "56210"},
          "com.apple.afc.shim.remote" => %{"Port" => "56211"}
        }

        {_mock, ep} =
          start_rsd_mock(
            tls,
            udid,
            fn -> services end,
            %{
              56_210 => &echo_tcp_handler/1,
              56_211 => afc_shim_handler(default_fs())
            },
            notify: test_pid
          )

        # 1. Explicit RSD.close/1 tears down both an idle AFC channel and a channel blocked in recv.
        assert {:ok, rsd} = RSD.open(udid, endpoint: ep, timeout: 10_000)
        assert {:ok, echo_ch} = RSD.open_service(rsd, "com.apple.raw.echo", timeout: 10_000)
        assert {:ok, afc_ch} = RSD.open_service(rsd, "com.apple.afc.shim.remote", timeout: 10_000)
        afc = AFC.from_channel(afc_ch)
        assert {:ok, ["DCIM", "hello.txt"]} = AFC.list_dir(afc, "/")

        blocked_reader =
          Task.async(fn ->
            Channel.recv(echo_ch, 1, 10_000)
          end)

        Process.sleep(50)
        assert :ok == RSD.close(rsd)
        assert_receive {:proxy_closed, _}, 2_000

        assert {:error, %Error{reason: :closed}} = Task.await(blocked_reader, 5_000)
        assert {:error, %Error{reason: :closed}} = Channel.send(echo_ch, "x", 1_000)
        assert {:error, %Error{reason: :closed}} = AFC.list_dir(afc, "/")

        # 2. Escaped channel from RSD.with_tunnel/3 is closed on scope exit.
        escaped_ch =
          RSD.with_tunnel(udid, [endpoint: ep, timeout: 10_000], fn scoped_rsd ->
            {:ok, ch} = RSD.open_service(scoped_rsd, "com.apple.raw.echo", timeout: 10_000)
            :ok = Channel.send(ch, "ok", 5_000)
            assert {:ok, "ok"} = Channel.recv(ch, 2, 5_000)
            ch
          end)

        assert_receive {:proxy_closed, _}, 2_000
        assert {:error, %Error{reason: :closed}} = Channel.recv(escaped_ch, 1, 1_000)

        # 3. Tunnel owner dying closes live channel owned by another process.
        tunnel_owner =
          spawn(fn ->
            {:ok, owned_rsd} = RSD.open(udid, endpoint: ep, timeout: 10_000)
            {:ok, ch} = RSD.open_service(owned_rsd, "com.apple.raw.echo", timeout: 10_000)
            :ok = Channel.controlling_process(ch, test_pid)
            send(test_pid, {:channel_from_owner, ch})

            receive do
              :die -> :ok
            end
          end)

        assert_receive {:channel_from_owner, ch3}, 5_000
        assert :ok == Channel.send(ch3, "live", 5_000)
        assert {:ok, "live"} = Channel.recv(ch3, 4, 5_000)

        send(tunnel_owner, :die)
        assert_receive {:proxy_closed, _}, 2_000
        assert eventually_channel_closed?(ch3, 100)
      end

      defp eventually_channel_closed?(_ch, 0), do: false

      defp eventually_channel_closed?(ch, attempts) do
        case Channel.recv(ch, 1, 100) do
          {:error, %Error{reason: :closed}} ->
            true

          _other ->
            Process.sleep(10)
            eventually_channel_closed?(ch, attempts - 1)
        end
      end
    end

    describe "stale entries after refresh and setup failures" do
      test "rejects removed services and follows moved ports after RSD.refresh/2", %{tls: tls} do
        udid = "00008120-RSD-STALE-REFRESH"

        v1_services = %{
          "com.apple.removed" => %{"Port" => "56301"},
          "com.apple.movable" => %{"Port" => "56302"}
        }

        v2_services = %{
          "com.apple.movable" => %{"Port" => "56303"},
          "com.apple.added" => %{"Port" => "56304"}
        }

        dir_agent = start_supervised!({Agent, fn -> v1_services end}, id: make_ref())

        {_mock, ep} =
          start_rsd_mock(
            tls,
            udid,
            fn -> Agent.get(dir_agent, & &1) end,
            %{
              56_301 => banner_tcp_handler("removed-v1"),
              56_302 => banner_tcp_handler("movable-v1"),
              56_303 => banner_tcp_handler("movable-v2"),
              56_304 => banner_tcp_handler("added-v2")
            }
          )

        assert {:ok, rsd} = RSD.open(udid, endpoint: ep, timeout: 10_000)
        on_exit(fn -> RSD.close(rsd) end)

        assert {:ok, "removed-v1"} =
                 RSD.with_service(rsd, "com.apple.removed", [timeout: 10_000], fn ch ->
                   Channel.recv(ch, 10, 5_000)
                 end)

        assert {:ok, "movable-v1"} =
                 RSD.with_service(rsd, "com.apple.movable", [timeout: 10_000], fn ch ->
                   Channel.recv(ch, 10, 5_000)
                 end)

        assert {:error, %Error{reason: :service_not_found, detail: "com.apple.added"}} =
                 RSD.open_service(rsd, "com.apple.added", timeout: 10_000)

        # Rotate directory on device and refresh over the live tunnel.
        Agent.update(dir_agent, fn _ -> v2_services end)
        assert {:ok, _refreshed} = RSD.refresh(rsd, timeout: 10_000)

        # Removed service is no longer openable.
        assert {:error, %Error{reason: :service_not_found, detail: "com.apple.removed"}} =
                 RSD.open_service(rsd, "com.apple.removed", timeout: 10_000)

        # Moved service connects to the new port.
        assert {:ok, "movable-v2"} =
                 RSD.with_service(rsd, "com.apple.movable", [timeout: 10_000], fn ch ->
                   Channel.recv(ch, 10, 5_000)
                 end)

        # Newly advertised service is openable.
        assert {:ok, "added-v2"} =
                 RSD.with_service(rsd, "com.apple.added", [timeout: 10_000], fn ch ->
                   Channel.recv(ch, 8, 5_000)
                 end)
      end

      test "handles missing services, unreachable ports, zero timeout, invalid args/opts, and closed tunnels",
           %{tls: tls} do
        udid = "00008120-RSD-SETUP-FAIL"
        secret = "secret-open-service-opt-777"

        services = %{
          "com.apple.unlistening" => %{"Port" => "56399"}
        }

        {_mock, ep} = start_rsd_mock(tls, udid, fn -> services end, %{})
        assert {:ok, rsd} = RSD.open(udid, endpoint: ep, timeout: 10_000)

        # Validation rejects invalid service names and options before I/O without echoing secrets.
        for bad_name <- ["", :atom, 123, <<0xFF, 0xFE>>] do
          assert_raise ArgumentError, "invalid service name", fn ->
            RSD.open_service(rsd, bad_name)
          end
        end

        for bad_opts <- [
              [unknown_opt: secret],
              [endpoint: secret],
              [pair_record: secret],
              [timeout: -1],
              :not_a_keyword_list
            ] do
          err =
            assert_raise ArgumentError, fn ->
              RSD.open_service(rsd, "com.apple.unlistening", bad_opts)
            end

          refute err.message =~ secret
        end

        # Missing service
        assert {:error, %Error{reason: :service_not_found, detail: "com.apple.missing"}} =
                 RSD.open_service(rsd, "com.apple.missing", timeout: 10_000)

        assert {:error, %Error{reason: :service_not_found, detail: "com.apple.missing"}} =
                 RSD.with_service(rsd, "com.apple.missing", [timeout: 10_000], fn _ch ->
                   flunk("callback must not run on missing service")
                 end)

        # Unreachable / connection refused port on mock device stack
        assert {:error, %Error{reason: :transport_error, detail: :econnrefused}} =
                 RSD.open_service(rsd, "com.apple.unlistening", timeout: 10_000)

        # Zero timeout on live tunnel returns :timeout
        assert {:error, %Error{reason: :timeout}} =
                 RSD.open_service(rsd, "com.apple.unlistening", timeout: 0)

        # Closed tunnel returns :closed (even with timeout: 0) and skips with_service callback
        assert :ok == RSD.close(rsd)

        assert {:error, %Error{reason: :closed}} =
                 RSD.open_service(rsd, "com.apple.unlistening", timeout: 0)

        assert {:error, %Error{reason: :closed}} =
                 RSD.with_service(rsd, "com.apple.unlistening", fn _ch ->
                   flunk("callback must not run on closed tunnel")
                 end)
      end
    end
  end
end
