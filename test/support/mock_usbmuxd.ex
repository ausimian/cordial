defmodule Cordial.Test.MockUsbmuxd do
  @moduledoc false

  # Mock Unix domain socket or TCP `usbmuxd` + `lockdownd` + custom service server
  # for end-to-end Layer 3 integration tests.

  use GenServer

  alias Cordial.Test.Sync
  alias Cordial.Transport.PairRecord
  alias Cordial.Wire.{LengthFrame, MuxFrame}

  defstruct [
    :endpoint,
    :listen_sock,
    :acceptor,
    :buid,
    :devices,
    :pair_records,
    :server_ssl_opts,
    :lockdown,
    :port_handlers,
    :listen_handler,
    :notify,
    listen_clients: [],
    events: []
  ]

  @tls_cache_key {__MODULE__, :tls_materials}

  @doc """
  Generates (and caches per test VM) self-signed root/server/client TLS test
  fixtures and a `usbmuxd` pair record map + `%Cordial.Transport.PairRecord{}`.
  """
  def tls_materials do
    case :persistent_term.get(@tls_cache_key, nil) do
      nil ->
        materials = build_tls_materials()
        :persistent_term.put(@tls_cache_key, materials)
        materials

      cached ->
        cached
    end
  end

  defp build_tls_materials do
    key_opts = [key: {:namedCurve, :secp256r1}, digest: :sha256]
    root = :public_key.pkix_test_root_cert("Cordial Mock Root", key_opts)
    other_root = :public_key.pkix_test_root_cert("Cordial Untrusted Root", key_opts)

    conf =
      :public_key.pkix_test_data(%{
        server_chain: %{root: root, intermediates: [], peer: key_opts},
        client_chain: %{root: root, intermediates: [], peer: key_opts}
      })

    untrusted_conf =
      :public_key.pkix_test_data(%{
        server_chain: %{root: other_root, intermediates: [], peer: key_opts},
        client_chain: %{root: root, intermediates: [], peer: key_opts}
      })

    host_cert_der = Keyword.fetch!(conf.client_config, :cert)
    {key_type, key_der} = Keyword.fetch!(conf.client_config, :key)
    root_cert_der = root.cert

    pair_record_map = %{
      "HostCertificate" =>
        Pealist.Data.new(:public_key.pem_encode([{:Certificate, host_cert_der, :not_encrypted}])),
      "HostPrivateKey" =>
        Pealist.Data.new(:public_key.pem_encode([{key_type, key_der, :not_encrypted}])),
      "RootCertificate" =>
        Pealist.Data.new(:public_key.pem_encode([{:Certificate, root_cert_der, :not_encrypted}])),
      "HostID" => "MOCK-HOST-ID-1234",
      "SystemBUID" => "MOCK-SYSTEM-BUID-5678"
    }

    {:ok, pair_record} = PairRecord.from_map(pair_record_map)

    %{
      pair_record_map: pair_record_map,
      pair_record: pair_record,
      server_ssl_opts:
        conf.server_config ++
          [
            :binary,
            active: false,
            packet: :raw,
            verify: :verify_peer,
            fail_if_no_peer_cert: true
          ],
      untrusted_server_ssl_opts:
        untrusted_conf.server_config ++ [:binary, active: false, packet: :raw]
    }
  end

  def start_link(opts \\ []) do
    GenServer.start_link(__MODULE__, opts)
  end

  def endpoint(mock), do: GenServer.call(mock, :endpoint)
  def events(mock), do: GenServer.call(mock, :events)
  def clear_events(mock), do: GenServer.call(mock, :clear_events)

  def attach_device(mock, dev) do
    GenServer.call(mock, {:attach_device, dev})
  end

  def detach_device(mock, device_id) do
    GenServer.call(mock, {:detach_device, device_id})
  end

  def disconnect_listeners(mock) do
    GenServer.call(mock, :disconnect_listeners)
  end

  def stop(mock) do
    GenServer.stop(mock, :normal, 5_000)
  catch
    :exit, _ -> :ok
  end

  # ---------------------------------------------------------------------------
  # GenServer callbacks
  # ---------------------------------------------------------------------------

  defp listen(:tcp, _opts) do
    ip = {127, 0, 0, 1}
    {:ok, socket} = :gen_tcp.listen(0, [:binary, ip: ip, active: false])
    {:ok, port} = :inet.port(socket)
    {{:tcp, ip, port}, socket}
  end

  defp listen(:local, opts) do
    path =
      Keyword.get_lazy(opts, :path, fn ->
        Sync.temp_socket_path("cordial_mock")
      end)

    File.rm(path)

    {:ok, listen_sock} =
      :gen_tcp.listen(0, [:binary, {:ifaddr, {:local, path}}, {:active, false}, {:packet, :raw}])

    {{:local, path}, listen_sock}
  end

  @impl GenServer
  def init(opts) do
    {endpoint, listen_sock} = listen(Keyword.get(opts, :listen, :local), opts)
    mock = self()
    acceptor = spawn_link(fn -> accept_loop(listen_sock, mock) end)

    default_lockdown = %{
      enable_session_ssl?: true,
      session_id: "MOCK-SESSION-001",
      query_type: "com.apple.mobile.lockdown",
      values: %{
        {nil, nil} => %{"DeviceName" => "Mock iPhone", "ProductVersion" => "18.2"},
        {nil, "DeviceName"} => "Mock iPhone",
        {"com.apple.disk_usage", "TotalDiskCapacity"} => 128_000_000_000
      },
      services: %{},
      start_session_error: nil,
      close_after_start_session?: false,
      stall_stop_session?: false,
      pair_response: %{"EscrowBag" => Pealist.Data.new("escrow")},
      pair_error: nil,
      validate_pair_error: nil,
      unpair_error: nil
    }

    lockdown = Map.merge(default_lockdown, Keyword.get(opts, :lockdown, %{}))

    state = %__MODULE__{
      endpoint: endpoint,
      listen_sock: listen_sock,
      acceptor: acceptor,
      buid: Keyword.get(opts, :buid, "MOCK-SYSTEM-BUID-5678"),
      devices: Keyword.get(opts, :devices, []),
      pair_records: Keyword.get(opts, :pair_records, %{}),
      server_ssl_opts: Keyword.get(opts, :server_ssl_opts),
      lockdown: lockdown,
      port_handlers: Keyword.get(opts, :port_handlers, %{}),
      listen_handler: Keyword.get(opts, :listen_handler),
      notify: Keyword.get(opts, :notify)
    }

    {:ok, state}
  end

  @impl GenServer
  def handle_call(:endpoint, _from, state) do
    {:reply, state.endpoint, state}
  end

  def handle_call(:events, _from, state) do
    {:reply, Enum.reverse(state.events), state}
  end

  def handle_call(:clear_events, _from, state) do
    {:reply, :ok, %{state | events: []}}
  end

  def handle_call(:snapshot, _from, state) do
    snap = %{
      buid: state.buid,
      devices: state.devices,
      pair_records: state.pair_records,
      server_ssl_opts: state.server_ssl_opts,
      lockdown: state.lockdown,
      port_handlers: state.port_handlers,
      listen_handler: state.listen_handler
    }

    {:reply, snap, state}
  end

  def handle_call({:register_listener, sock, ack}, _from, state) do
    case :gen_tcp.send(sock, ack) do
      :ok ->
        # Immediately send currently attached devices as Attached events, matching usbmuxd.
        Enum.each(state.devices, fn dev ->
          send_mux_plist(sock, 0, attached_payload(dev))
        end)

        {:reply, :ok, %{state | listen_clients: [sock | state.listen_clients]}}

      {:error, _reason} ->
        {:reply, :ok, state}
    end
  end

  def handle_call({:register_listener_only, sock, initial_payload}, _from, state) do
    case :gen_tcp.send(sock, initial_payload) do
      :ok ->
        {:reply, :ok, %{state | listen_clients: [sock | state.listen_clients]}}

      {:error, _reason} ->
        {:reply, :ok, state}
    end
  end

  def handle_call({:attach_device, dev}, _from, state) do
    devices =
      state.devices
      |> Enum.reject(&(&1.id == dev.id))
      |> Kernel.++([dev])

    payload = attached_payload(dev)
    alive = broadcast_mux(state.listen_clients, payload)
    {:reply, :ok, %{state | devices: devices, listen_clients: alive}}
  end

  def handle_call({:detach_device, device_id}, _from, state) do
    devices = Enum.reject(state.devices, &(&1.id == device_id))
    payload = %{"MessageType" => "Detached", "DeviceID" => device_id}
    alive = broadcast_mux(state.listen_clients, payload)
    {:reply, :ok, %{state | devices: devices, listen_clients: alive}}
  end

  def handle_call(:disconnect_listeners, _from, state) do
    Enum.each(state.listen_clients, &:gen_tcp.close/1)
    {:reply, :ok, %{state | listen_clients: []}}
  end

  def handle_call({:record_event, event}, _from, state) do
    if is_pid(state.notify) do
      send(state.notify, {:mock_event, event})
    end

    {:reply, :ok, %{state | events: [event | state.events]}}
  end

  @impl GenServer
  def terminate(_reason, state) do
    Enum.each(state.listen_clients, &:gen_tcp.close/1)
    _ = :gen_tcp.close(state.listen_sock)

    case state.endpoint do
      {:local, path} -> File.rm(path)
      {:tcp, _, _} -> :ok
    end

    :ok
  end

  # ---------------------------------------------------------------------------
  # Socket acceptor & usbmuxd protocol loop
  # ---------------------------------------------------------------------------

  defp accept_loop(listen_sock, mock) do
    case :gen_tcp.accept(listen_sock) do
      {:ok, client_sock} ->
        pid = spawn(fn -> handle_usbmux_client(client_sock, mock) end)
        :ok = :gen_tcp.controlling_process(client_sock, pid)
        send(pid, :go)
        accept_loop(listen_sock, mock)

      {:error, _closed} ->
        :ok
    end
  end

  defp handle_usbmux_client(sock, mock) do
    receive do
      :go -> :ok
    end

    case recv_mux_plist(sock) do
      {:ok, %{tag: tag, payload: payload}} ->
        dispatch_usbmux_message(sock, tag, payload, mock)

      {:error, _} ->
        :gen_tcp.close(sock)
    end
  end

  defp dispatch_usbmux_message(sock, tag, %{"MessageType" => "ListDevices"}, mock) do
    record(mock, :list_devices)
    snap = snapshot(mock)

    device_list =
      Enum.map(snap.devices, fn dev ->
        %{
          "DeviceID" => dev.id,
          "MessageType" => "Attached",
          "Properties" => device_properties(dev)
        }
      end)

    send_mux_plist(sock, tag, %{"DeviceList" => device_list})
    :gen_tcp.close(sock)
  end

  defp dispatch_usbmux_message(sock, tag, %{"MessageType" => "ReadBUID"}, mock) do
    record(mock, :read_buid)
    snap = snapshot(mock)
    send_mux_plist(sock, tag, %{"BUID" => snap.buid})
    :gen_tcp.close(sock)
  end

  defp dispatch_usbmux_message(
         sock,
         tag,
         %{"MessageType" => "ReadPairRecord", "PairRecordID" => udid},
         mock
       ) do
    record(mock, {:read_pair_record, udid})
    snap = snapshot(mock)

    case Map.fetch(snap.pair_records, udid) do
      {:ok, pr_map} ->
        {:ok, xml} = Pealist.encode_xml(pr_map)
        send_mux_plist(sock, tag, %{"PairRecordData" => Pealist.Data.new(xml)})

      :error ->
        send_mux_plist(sock, tag, %{"MessageType" => "Result", "Number" => 2})
    end

    :gen_tcp.close(sock)
  end

  defp dispatch_usbmux_message(sock, tag, %{"MessageType" => "Listen"}, mock) do
    record(mock, :listen)
    snap = snapshot(mock)

    case snap.listen_handler do
      nil ->
        {:ok, ack} = MuxFrame.encode_plist(tag, %{"MessageType" => "Result", "Number" => 0})
        :ok = GenServer.call(mock, {:register_listener, sock, ack})
        # Keep the process alive until client closes
        keep_listener_open(sock)

      {:reject, code} when is_integer(code) ->
        send_mux_plist(sock, tag, %{"MessageType" => "Result", "Number" => code})
        :gen_tcp.close(sock)

      :close ->
        :gen_tcp.close(sock)

      :stall ->
        keep_listener_open(sock)

      {:coalesce_initial, devices} when is_list(devices) ->
        {:ok, ack} = MuxFrame.encode_plist(tag, %{"MessageType" => "Result", "Number" => 0})

        initial_frames =
          Enum.map_join(devices, fn dev ->
            {:ok, frame} = MuxFrame.encode_plist(0, attached_payload(dev))
            frame
          end)

        :ok =
          GenServer.call(
            mock,
            {:register_listener_only, sock, <<ack::binary, initial_frames::binary>>}
          )

        keep_listener_open(sock)

      handler when is_function(handler, 2) ->
        handler.(sock, tag)
        :gen_tcp.close(sock)
    end
  end

  defp dispatch_usbmux_message(
         sock,
         tag,
         %{
           "MessageType" => "Connect",
           "DeviceID" => dev_id,
           "PortNumber" => swapped_port
         },
         mock
       ) do
    port = MuxFrame.swap16(swapped_port)
    record(mock, {:connect, dev_id, port})
    snap = snapshot(mock)
    handle_connect(sock, tag, dev_id, port, snap, mock)
  end

  defp dispatch_usbmux_message(sock, tag, other, mock) do
    record(mock, {:unknown_mux, other})
    send_mux_plist(sock, tag, %{"MessageType" => "Result", "Number" => 1})
    :gen_tcp.close(sock)
  end

  defp keep_listener_open(sock) do
    case :gen_tcp.recv(sock, 0, 60_000) do
      {:ok, _data} -> keep_listener_open(sock)
      {:error, :timeout} -> keep_listener_open(sock)
      {:error, _} -> :gen_tcp.close(sock)
    end
  end

  defp handle_connect(sock, tag, dev_id, port, snap, mock) do
    device = Enum.find(snap.devices, &(&1.id == dev_id))

    cond do
      device == nil ->
        send_mux_plist(sock, tag, %{"MessageType" => "Result", "Number" => 2})
        :gen_tcp.close(sock)

      port == 62_078 ->
        send_mux_plist(sock, tag, %{"MessageType" => "Result", "Number" => 0})
        lockdown_loop(:tcp, sock, snap, mock, %{session_id: nil, tls?: false})

      Map.has_key?(snap.port_handlers, {dev_id, port}) ->
        handler = Map.fetch!(snap.port_handlers, {dev_id, port})
        run_port_handler(sock, tag, handler)

      true ->
        case find_service_by_port(snap.lockdown.services, port) do
          {:ok, service_cfg} ->
            send_mux_plist(sock, tag, %{"MessageType" => "Result", "Number" => 0})
            run_service_handler(sock, service_cfg, snap, mock)

          :error ->
            send_mux_plist(sock, tag, %{"MessageType" => "Result", "Number" => 3})
            :gen_tcp.close(sock)
        end
    end
  end

  defp run_port_handler(sock, tag, {:with_banner, banner, handler}) do
    {:ok, result_frame} =
      MuxFrame.encode_plist(tag, %{"MessageType" => "Result", "Number" => 0})

    # Send Result and initial banner bytes in a single write to test zero over-read
    :ok = :gen_tcp.send(sock, <<result_frame::binary, banner::binary>>)
    handler.(sock)
    :gen_tcp.close(sock)
  end

  defp run_port_handler(sock, tag, handler) when is_function(handler, 1) do
    send_mux_plist(sock, tag, %{"MessageType" => "Result", "Number" => 0})
    handler.(sock)
    :gen_tcp.close(sock)
  end

  defp run_service_handler(sock, service_cfg, snap, mock) do
    ssl? = Map.get(service_cfg, :ssl?, false)
    ssl_opts = Map.get(service_cfg, :server_ssl_opts, snap.server_ssl_opts)
    handler = Map.fetch!(service_cfg, :handler)

    if ssl? do
      case :ssl.handshake(sock, ssl_opts, 5_000) do
        {:ok, ssl_sock} ->
          record(mock, {:service_tls_upgraded, service_cfg.port})
          handler.(:ssl, ssl_sock)
          :ssl.close(ssl_sock)

        {:error, reason} ->
          record(mock, {:service_tls_failed, reason})
          :gen_tcp.close(sock)
      end
    else
      handler.(:tcp, sock)
      :gen_tcp.close(sock)
    end
  end

  defp find_service_by_port(services, port) do
    case Enum.find(services, fn {_name, cfg} -> cfg.port == port end) do
      {_name, cfg} -> {:ok, cfg}
      nil -> :error
    end
  end

  # ---------------------------------------------------------------------------
  # Mock lockdownd loop
  # ---------------------------------------------------------------------------

  defp lockdown_loop(mode, sock, snap, mock, state) do
    case recv_length_plist(mode, sock) do
      {:ok, %{"Request" => req} = msg} ->
        record(mock, {:lockdown, req, state.tls?, msg})
        handle_lockdown_request(req, msg, mode, sock, snap, mock, state)

      {:error, :closed} ->
        if pid = snap.lockdown[:notify_close], do: send(pid, :lockdown_closed)
        close_sock(mode, sock)

      {:error, _} ->
        close_sock(mode, sock)
    end
  end

  defp handle_lockdown_request("QueryType", _msg, mode, sock, snap, mock, state) do
    send_length_plist(mode, sock, %{"Request" => "QueryType", "Type" => snap.lockdown.query_type})
    lockdown_loop(mode, sock, snap, mock, state)
  end

  defp handle_lockdown_request("GetValue", msg, mode, sock, snap, mock, state) do
    domain = Map.get(msg, "Domain")
    key = Map.get(msg, "Key")

    case Map.fetch(snap.lockdown.values, {domain, key}) do
      {:ok, val} ->
        send_length_plist(mode, sock, %{"Request" => "GetValue", "Value" => val})

      :error ->
        send_length_plist(mode, sock, %{"Request" => "GetValue", "Error" => "MissingValue"})
    end

    lockdown_loop(mode, sock, snap, mock, state)
  end

  defp handle_lockdown_request("Pair", _msg, mode, sock, snap, mock, state) do
    if err = snap.lockdown.pair_error do
      send_length_plist(mode, sock, %{"Request" => "Pair", "Error" => err})
    else
      send_length_plist(mode, sock, Map.put(snap.lockdown.pair_response, "Request", "Pair"))
    end

    lockdown_loop(mode, sock, snap, mock, state)
  end

  defp handle_lockdown_request("ValidatePair", _msg, mode, sock, snap, mock, state) do
    if err = snap.lockdown.validate_pair_error do
      send_length_plist(mode, sock, %{"Request" => "ValidatePair", "Error" => err})
    else
      send_length_plist(mode, sock, %{"Request" => "ValidatePair"})
    end

    lockdown_loop(mode, sock, snap, mock, state)
  end

  defp handle_lockdown_request("Unpair", _msg, mode, sock, snap, mock, state) do
    if err = snap.lockdown.unpair_error do
      send_length_plist(mode, sock, %{"Request" => "Unpair", "Error" => err})
    else
      send_length_plist(mode, sock, %{"Request" => "Unpair"})
    end

    lockdown_loop(mode, sock, snap, mock, state)
  end

  defp handle_lockdown_request("StartSession", _msg, mode, sock, snap, mock, state) do
    if err = snap.lockdown.start_session_error do
      send_length_plist(mode, sock, %{"Request" => "StartSession", "Error" => err})
      lockdown_loop(mode, sock, snap, mock, state)
    else
      sid = snap.lockdown.session_id
      ssl? = snap.lockdown.enable_session_ssl?

      send_length_plist(mode, sock, %{
        "Request" => "StartSession",
        "SessionID" => sid,
        "EnableSessionSSL" => ssl?
      })

      if ssl? do
        finish_start_session_ssl(mode, sock, snap, mock, state, sid)
      else
        continue_after_start_session(mode, sock, snap, mock, %{
          state
          | session_id: sid,
            tls?: false
        })
      end
    end
  end

  defp handle_lockdown_request(
         "StartService",
         %{"Service" => service_name},
         mode,
         sock,
         snap,
         mock,
         state
       ) do
    case Map.fetch(snap.lockdown.services, service_name) do
      {:ok, cfg} ->
        send_length_plist(mode, sock, %{
          "Request" => "StartService",
          "Service" => service_name,
          "Port" => cfg.port,
          "EnableServiceSSL" => Map.get(cfg, :ssl?, false)
        })

      :error ->
        send_length_plist(mode, sock, %{
          "Request" => "StartService",
          "Error" => "InvalidService"
        })
    end

    lockdown_loop(mode, sock, snap, mock, state)
  end

  defp handle_lockdown_request("StopSession", msg, mode, sock, snap, mock, state) do
    record(mock, {:stop_session, Map.get(msg, "SessionID")})

    if snap.lockdown.stall_stop_session? do
      _ = recv_exact(mode, sock, 1)
      close_sock(mode, sock)
    else
      send_length_plist(mode, sock, %{"Request" => "StopSession"})

      if state.tls? do
        close_sock(mode, sock)
      else
        lockdown_loop(mode, sock, snap, mock, %{state | session_id: nil})
      end
    end
  end

  defp handle_lockdown_request(other, _msg, mode, sock, snap, mock, state) do
    send_length_plist(mode, sock, %{"Request" => other, "Error" => "InvalidRequest"})
    lockdown_loop(mode, sock, snap, mock, state)
  end

  defp finish_start_session_ssl(mode, sock, snap, mock, state, sid) do
    case :ssl.handshake(sock, snap.server_ssl_opts, 5_000) do
      {:ok, ssl_sock} ->
        record(mock, :lockdown_tls_upgraded)

        continue_after_start_session(:ssl, ssl_sock, snap, mock, %{
          state
          | session_id: sid,
            tls?: true
        })

      {:error, reason} ->
        record(mock, {:lockdown_tls_failed, reason})
        close_sock(mode, sock)
    end
  end

  defp continue_after_start_session(mode, sock, snap, mock, state) do
    if snap.lockdown.close_after_start_session? do
      close_sock(mode, sock)
    else
      lockdown_loop(mode, sock, snap, mock, state)
    end
  end

  # ---------------------------------------------------------------------------
  # Wire helpers
  # ---------------------------------------------------------------------------

  defp recv_mux_plist(sock) do
    with {:ok,
          <<size::unsigned-little-32, version::unsigned-little-32, message::unsigned-little-32,
            tag::unsigned-little-32>>} <- :gen_tcp.recv(sock, 16, 5_000),
         payload_size = size - 16,
         {:ok, payload} <- recv_exact(:tcp, sock, payload_size) do
      MuxFrame.decode_raw_plist({version, message, tag, payload})
    end
  end

  defp send_mux_plist(sock, tag, payload) do
    {:ok, frame} = MuxFrame.encode_plist(tag, payload)
    :gen_tcp.send(sock, frame)
  end

  defp recv_length_plist(mode, sock) do
    with {:ok, <<size::unsigned-big-32>>} <- recv_exact(mode, sock, 4),
         {:ok, payload} <- recv_exact(mode, sock, size) do
      LengthFrame.decode_raw_plist(payload)
    end
  end

  defp send_length_plist(mode, sock, payload) do
    {:ok, frame} = LengthFrame.encode_plist(payload)
    send_raw(mode, sock, frame)
  end

  defp recv_exact(_mode, _sock, 0), do: {:ok, <<>>}
  defp recv_exact(:tcp, sock, size), do: :gen_tcp.recv(sock, size, 5_000)
  defp recv_exact(:ssl, sock, size), do: :ssl.recv(sock, size, 5_000)

  defp send_raw(:tcp, sock, data), do: :gen_tcp.send(sock, data)
  defp send_raw(:ssl, sock, data), do: :ssl.send(sock, data)

  defp close_sock(:tcp, sock), do: :gen_tcp.close(sock)
  defp close_sock(:ssl, sock), do: :ssl.close(sock)

  defp attached_payload(dev) do
    %{
      "MessageType" => "Attached",
      "DeviceID" => dev.id,
      "Properties" => device_properties(dev)
    }
  end

  defp device_properties(dev) do
    base = %{
      "DeviceID" => dev.id,
      "SerialNumber" => dev.udid,
      "ConnectionType" => Map.get(dev, :connection_type, "USB")
    }

    base
    |> maybe_put("ProductID", Map.get(dev, :product_id))
    |> maybe_put("LocationID", Map.get(dev, :location_id))
    |> maybe_put("NetworkAddress", Map.get(dev, :network_address))
  end

  defp maybe_put(map, _key, nil), do: map
  defp maybe_put(map, key, val), do: Map.put(map, key, val)

  defp broadcast_mux(clients, payload) do
    Enum.filter(clients, fn sock ->
      send_mux_plist(sock, 0, payload) == :ok
    end)
  end

  defp snapshot(mock), do: GenServer.call(mock, :snapshot)

  defp record(mock, event) do
    GenServer.call(mock, {:record_event, event}, 5_000)
  catch
    :exit, _ -> :ok
  end
end
