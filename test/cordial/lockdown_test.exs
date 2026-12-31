defmodule Cordial.LockdownTest do
  use ExUnit.Case, async: true

  import ExUnit.CaptureLog

  alias Cordial.{Deadline, Device, Error, Lockdown, Session}
  alias Cordial.Lockdown.Conn
  alias Cordial.Test.{FakeTransport, MockUsbmuxd, Sync}
  alias Cordial.Wire.{LengthFrame, MuxFrame}

  # `FakeTransport`, except that the calling process can ask `recv/3` to
  # raise (`:raise`), wait for a named `{:device_request, ...}` and return
  # `:timeout` (`{:timeout_on_recv, request}`), advance `Deadline`'s clock
  # after sending a request, receiving a reply payload, or completing
  # `upgrade_tls/3`, or return a post-deadline TLS error directly without
  # calling `FakeTransport`.
  defmodule RaisingTransport do
    @behaviour Cordial.Transport

    alias Cordial.Deadline
    alias Cordial.Test.FakeTransport

    @header_size 4

    @impl true
    def recv(sock, length, timeout) do
      case Process.get(__MODULE__) do
        :raise ->
          raise("recv failed")

        {:timeout_on_recv, request_name} when length > 0 ->
          receive do
            {:device_request, %{"Request" => ^request_name}} = msg ->
              Kernel.send(self(), msg)
          after
            5_000 -> raise("timed out waiting for #{request_name}")
          end

          {:error, :timeout}

        mode ->
          result = FakeTransport.recv(sock, length, timeout)

          with {:expire_after_recv, now_ms} <- mode,
               true <- length > @header_size,
               {:ok, _payload} <- result do
            Deadline.put_now(now_ms)
            Kernel.send(self(), {:reply_received, length})
          end

          result
      end
    end

    @impl true
    def send(sock, payload, timeout) do
      result = FakeTransport.send(sock, payload, timeout)

      with {:expire_after_send, now_ms} <- Process.get(__MODULE__),
           :ok <- result do
        Deadline.put_now(now_ms)
      end

      result
    end

    @impl true
    defdelegate connect(endpoint, timeout), to: FakeTransport

    @impl true
    def upgrade_tls(sock, creds, timeout) do
      case Process.get(__MODULE__) do
        {:expire_after_upgrade_tls, now_ms} ->
          result = FakeTransport.upgrade_tls(sock, creds, timeout)
          with {:ok, _sock} <- result, do: Deadline.put_now(now_ms)
          result

        {:expire_with_tls_error, reason, now_ms} ->
          Kernel.send(self(), {:upgrade_tls_called, timeout})
          Deadline.put_now(now_ms)
          {:error, reason}

        _other ->
          FakeTransport.upgrade_tls(sock, creds, timeout)
      end
    end

    @impl true
    defdelegate setopts(sock, opts), to: FakeTransport
    @impl true
    defdelegate controlling_process(sock, pid), to: FakeTransport
    @impl true
    defdelegate close(sock), to: FakeTransport

    @impl true
    def close(sock, timeout) do
      Kernel.send(self(), {:close_timeout, timeout})
      FakeTransport.close(sock)
    end

    @impl true
    defdelegate handle_msg(msg, sock), to: FakeTransport
  end

  setup_all do
    {:ok, tls: MockUsbmuxd.tls_materials()}
  end

  defp start_mock(opts) do
    {:ok, mock} = MockUsbmuxd.start_link(opts)
    on_exit(fn -> MockUsbmuxd.stop(mock) end)
    {mock, MockUsbmuxd.endpoint(mock)}
  end

  defp lockdown_requests(mock) do
    for {:lockdown, request, _tls?, _msg} <- MockUsbmuxd.events(mock), do: request
  end

  # Connects over `FakeTransport` to a device that answers each `lockdownd`
  # request with the next step of `script`: `{:reply, map}`, `{:raw, bytes}`,
  # `:silent`, `:close` or `{:error, reason}`. Each request is forwarded to the
  # test as `{:device_request, map}`.
  defp scripted_device(script, opts \\ []) do
    endpoint = start_supervised!({FakeTransport, notify: self()}, id: make_ref())
    test = self()

    spawn_link(fn ->
      :ok = FakeTransport.attach_peer(endpoint)
      {:ok, frame} = FakeTransport.peer_recv(endpoint, 5_000)
      {:ok, %{tag: tag}} = MuxFrame.decode_plist(frame)
      {:ok, connected} = MuxFrame.encode_plist(tag, %{"MessageType" => "Result", "Number" => 0})
      :ok = FakeTransport.peer_send(endpoint, connected)
      play(endpoint, test, script)
    end)

    opts = Keyword.merge([transport: FakeTransport, endpoint: endpoint], opts)
    {:ok, conn} = Lockdown.connect(%Device{id: 8, udid: "aa"}, opts)
    assert_received {:fake_transport_connected, id}
    assert_received {:fake_transport_sent, ^id, _connect}
    %{conn: conn, endpoint: endpoint, id: id}
  end

  # Stay attached once the script is exhausted: a peer exit closes the connection.
  defp play(_endpoint, _test, []), do: Process.sleep(:infinity)

  defp play(endpoint, test, [step | rest]) do
    case FakeTransport.peer_recv(endpoint, :infinity) do
      {:ok, <<size::unsigned-big-32, body::binary-size(size)>>} ->
        {:ok, request} = LengthFrame.decode_raw_plist(body)
        send(test, {:device_request, request})
        respond(endpoint, step)
        play(endpoint, test, rest)

      {:error, _reason} ->
        :ok
    end
  end

  defp respond(endpoint, {:reply, message}) do
    {:ok, frame} = LengthFrame.encode_plist(message)
    :ok = FakeTransport.peer_send(endpoint, frame)
  end

  defp respond(endpoint, {:raw, bytes}), do: :ok = FakeTransport.peer_send(endpoint, bytes)
  defp respond(_endpoint, :silent), do: :ok
  defp respond(endpoint, :close), do: :ok = FakeTransport.peer_close(endpoint)
  defp respond(endpoint, {:error, reason}), do: :ok = FakeTransport.peer_error(endpoint, reason)

  @type_reply {:reply, %{"Type" => "com.apple.mobile.lockdown"}}
  @session_reply {:reply, %{"SessionID" => "sid", "EnableSessionSSL" => false}}
  @record %{"HostID" => "host", "SystemBUID" => "buid"}

  defp scripted_session(script, opts \\ []) do
    device = scripted_device([@session_reply | script], opts)
    {:ok, session} = Lockdown.start_session(device.conn, pair_record: @record)
    assert_received {:device_request, %{"Request" => "StartSession"}}
    Map.put(device, :session, session)
  end

  defp refute_closed(id), do: refute_received({:fake_transport_closed, ^id})

  describe "connect/2" do
    setup do
      {mock, ep} =
        start_mock(
          devices: [%{id: 8, udid: "aa"}],
          lockdown: %{enable_session_ssl?: false, notify_close: self()}
        )

      %{mock: mock, ep: ep}
    end

    test "returns a value for a UDID or device without authenticating", %{mock: mock, ep: ep} do
      assert {:ok, conn} = Lockdown.connect("aa", endpoint: ep)
      assert %Device{id: 8, udid: "aa"} = device = Conn.device(conn)
      assert inspect(conn) == "#Cordial.Lockdown.Conn<aa>"
      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(conn)
      assert :ok = Lockdown.close(conn)
      assert_receive :lockdown_closed, 5_000

      MockUsbmuxd.clear_events(mock)
      assert {:ok, conn} = Lockdown.connect(device)
      assert {:ok, "Mock iPhone"} = Lockdown.get_value(conn, key: "DeviceName")
      assert :ok = Lockdown.close(conn)

      events = MockUsbmuxd.events(mock)
      refute :list_devices in events
      refute Enum.any?(events, &match?({:read_pair_record, _}, &1))
      assert ["GetValue"] == lockdown_requests(mock)
    end

    test "reports absent devices and refused sockets", %{ep: ep} do
      assert {:error, %Error{reason: :device_not_found, detail: "UNKNOWN"}} =
               Lockdown.connect("UNKNOWN", endpoint: ep)

      path = Sync.temp_socket_path("cordial_refused")
      {:ok, listener} = :gen_tcp.listen(0, [:binary, ifaddr: {:local, path}, active: false])
      on_exit(fn -> File.rm(path) end)
      :ok = :gen_tcp.close(listener)

      assert {:error, %Error{reason: :transport_error, detail: :econnrefused}} =
               Lockdown.connect("UDID", endpoint: {:local, path})
    end

    test "an oversized Unix endpoint raises" do
      assert_raise ArgumentError, ~r/invalid endpoint/, fn ->
        Lockdown.connect("aa", endpoint: {:local, "/" <> String.duplicate("x", 512)})
      end
    end

    test "a TCP hostname works for both discovery and tunnel setup" do
      {_mock, {:tcp, _, port}} = start_mock(listen: :tcp, devices: [%{id: 7, udid: "aa"}])
      assert {:ok, conn} = Lockdown.connect("aa", endpoint: {:tcp, "localhost", port})
      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(conn)
      assert :ok = Lockdown.close(conn)
    end

    test "a fragmented Connect reply waits for the entire frame before switching protocols" do
      {:ok, listener} = :gen_tcp.listen(0, [:binary, ip: {127, 0, 0, 1}, active: false])
      {:ok, port} = :inet.port(listener)
      ep = {:tcp, {127, 0, 0, 1}, port}
      opener = Task.async(fn -> Lockdown.connect(%Device{id: 7}, endpoint: ep) end)
      {:ok, peer} = :gen_tcp.accept(listener, 5_000)
      assert {:ok, _request} = :gen_tcp.recv(peer, 0, 5_000)

      {:ok, <<prefix::binary-size(8), rest::binary>>} =
        MuxFrame.encode_plist(1, %{"MessageType" => "Result", "Number" => 0})

      :ok = :gen_tcp.send(peer, prefix)
      assert Task.yield(opener, 30) == nil
      :ok = :gen_tcp.send(peer, rest)
      assert {:ok, conn} = Task.await(opener)
      assert inspect(conn) == "#Cordial.Lockdown.Conn<device 7>"

      # The opener owned the socket and has exited.
      assert {:error, :closed} = :gen_tcp.recv(peer, 0, 5_000)
      :gen_tcp.close(listener)
    end

    test "the socket closes when its owner exits", %{ep: ep} do
      parent = self()

      {owner, ref} =
        spawn_monitor(fn ->
          {:ok, conn} = Lockdown.connect("aa", endpoint: ep)
          send(parent, {:conn, conn})
          Process.sleep(:infinity)
        end)

      assert_receive {:conn, conn}, 5_000
      refute_received :lockdown_closed
      Process.exit(owner, :kill)
      assert_receive {:DOWN, ^ref, :process, ^owner, :killed}, 5_000
      assert_receive :lockdown_closed, 5_000
      assert {:error, %Error{reason: :closed}} = Lockdown.query_type(conn)
    end

    test "controlling_process/2 hands a connection or session to another process",
         %{ep: ep, tls: tls} do
      parent = self()

      handed_over = fn fun ->
        Task.async(fn ->
          {:ok, conn} = Lockdown.connect("aa", endpoint: ep)
          fun.(conn)
        end)
        |> Task.await()
      end

      conn =
        handed_over.(fn conn ->
          assert :ok = Conn.controlling_process(conn, parent)
          conn
        end)

      refute_received :lockdown_closed
      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(conn)
      assert :ok = Lockdown.close(conn)
      assert_receive :lockdown_closed, 5_000

      session =
        handed_over.(fn conn ->
          {:ok, session} = Lockdown.start_session(conn, pair_record: tls.pair_record)
          assert :ok = Session.controlling_process(session, parent)
          session
        end)

      refute_received :lockdown_closed
      assert %Device{udid: "aa"} = Session.device(session)
      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(session)
      assert :ok = Lockdown.stop_session(session)
      assert_receive :lockdown_closed, 5_000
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
      assert {:ok, "com.apple.mobile.lockdown"} =
               Lockdown.with_connection(device, &Lockdown.query_type/1)

      assert_receive :lockdown_closed, 5_000
      opts = [endpoint: ep]

      assert {:ok, %{"Request" => "Pair"}} =
               Lockdown.with_connection("aa", opts, fn conn ->
                 assert {:error, %Error{reason: :not_authenticated}} =
                          Lockdown.start_service(conn, "com.apple.afc")

                 Lockdown.pair(conn, pair_record: tls.pair_record_map)
               end)

      assert_receive :lockdown_closed, 5_000
      refute {:read_pair_record, "aa"} in MockUsbmuxd.events(mock)
      assert ["QueryType", "Pair"] == lockdown_requests(mock)
    end

    test "preserves raises, throws and exits after closing the socket", %{device: device} do
      run = fn fun -> Lockdown.with_connection(device, fn _conn -> fun.() end) end

      assert_raise RuntimeError, "failed", fn -> run.(fn -> raise "failed" end) end
      assert catch_throw(run.(fn -> throw(:cancelled) end)) == :cancelled
      assert catch_exit(run.(fn -> exit(:aborted) end)) == :aborted

      for _ <- 1..3, do: assert_receive(:lockdown_closed, 5_000)
    end

    test "closes a manually started session without sending StopSession",
         %{device: device, mock: mock, tls: tls} do
      session =
        Lockdown.with_connection(device, fn conn ->
          assert {:ok, session} = Lockdown.start_session(conn, pair_record: tls.pair_record)
          session
        end)

      assert_receive :lockdown_closed, 5_000
      refute "StopSession" in lockdown_requests(mock)
      assert {:error, %Error{reason: :closed}} = Lockdown.query_type(session)
    end

    test "an explicit close inside the callback is safe", %{device: device} do
      assert :done =
               Lockdown.with_connection(device, fn conn ->
                 assert :ok = Lockdown.close(conn)
                 assert :ok = Lockdown.close(conn)
                 :done
               end)

      assert_receive :lockdown_closed, 5_000
    end

    test "caller death during the callback closes the socket", %{device: device} do
      parent = self()

      caller =
        spawn(fn ->
          Lockdown.with_connection(device, fn _conn ->
            send(parent, :connected)
            Process.sleep(:infinity)
          end)
        end)

      on_exit(fn -> Process.exit(caller, :kill) end)
      assert_receive :connected, 5_000
      Process.exit(caller, :kill)
      assert_receive :lockdown_closed, 5_000
    end

    test "a setup error skips the callback", %{ep: ep} do
      assert {:error, %Error{reason: :device_not_found}} =
               Lockdown.with_connection("UNKNOWN", [endpoint: ep], fn _ ->
                 flunk("unexpected callback")
               end)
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

      {:ok, conn} = Lockdown.connect("UDID-FULL-10", endpoint: ep)

      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(conn)

      assert {:ok, %{"DeviceName" => "Mock iPhone", "ProductVersion" => "18.2"}} =
               Lockdown.get_value(conn)

      assert {:ok, "Mock iPhone"} = Lockdown.get_value(conn, key: "DeviceName")

      assert {:ok, 128_000_000_000} =
               Lockdown.get_value(conn, domain: "com.apple.disk_usage", key: "TotalDiskCapacity")

      # Privileged requests on a connection fail without hitting the wire and
      # leave it open.
      assert {:error, %Error{reason: :not_authenticated}} =
               Lockdown.start_service(conn, "com.apple.mobile.diagnostics_relay")

      assert {:error, %Error{reason: :not_authenticated}} = Lockdown.stop_session(conn)
      refute Enum.any?(lockdown_requests(mock), &(&1 in ["StartService", "StopSession"]))

      # StartSession auto-fetches the pair record from usbmuxd and upgrades to TLS.
      assert {:ok, session} = Lockdown.start_session(conn)
      assert inspect(session) == "#Cordial.Session<UDID-FULL-10>"

      assert {:error, %Error{reason: :invalid_state, detail: :session_active}} =
               Lockdown.start_session(session)

      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(session)
      assert {:ok, "Mock iPhone"} = Lockdown.get_value(session, key: "DeviceName")

      assert {:ok, %{port: 51_234, ssl?: true}} ==
               Lockdown.start_service(session, "com.apple.mobile.diagnostics_relay")

      # A device error leaves the session usable.
      assert {:error, %Error{reason: :lockdown_error, detail: "InvalidService"}} ==
               Lockdown.start_service(session, "com.apple.does.not.exist")

      assert {:ok, "Mock iPhone"} = Lockdown.get_value(session, key: "DeviceName")

      # StopSession sends the active SessionID and closes the connection.
      assert :ok == Lockdown.stop_session(session)
      assert {:error, %Error{reason: :closed}} = Lockdown.query_type(session)
      assert {:error, %Error{reason: :closed}} = Lockdown.stop_session(session)
      assert :ok = Lockdown.close(session)

      events = MockUsbmuxd.events(mock)
      assert {:read_pair_record, "UDID-FULL-10"} in events
      assert :lockdown_tls_upgraded in events
      assert Enum.any?(events, &match?({:lockdown, "StartService", true, _}, &1))
      assert {:stop_session, "MOCK-SESSION-001"} in events
    end

    test "start_session works with an explicit %PairRecord{} and EnableSessionSSL: false",
         %{tls: tls} do
      dev = %Device{id: 11, udid: "UDID-STRUCT-11", connection_type: :usb}

      {mock, ep} =
        start_mock(
          devices: [%{id: 11, udid: "UDID-STRUCT-11", connection_type: "USB"}],
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{enable_session_ssl?: false, notify_close: self()}
        )

      {:ok, conn} = Lockdown.connect(dev, endpoint: ep)
      assert {:ok, session} = Lockdown.start_session(conn, pair_record: tls.pair_record)
      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(session)

      # The struct holds decoded keys, so pairing still needs a wire record.
      assert {:error, %Error{reason: :invalid_option}} = Lockdown.pair(session)

      # A plaintext session closes on StopSession too.
      assert :ok == Lockdown.stop_session(session)
      assert_receive :lockdown_closed, 5_000
      assert {:error, %Error{reason: :closed}} = Lockdown.query_type(session)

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
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{enable_session_ssl?: false}
        )

      {:ok, conn} = Lockdown.connect("UDID-PAIR-12", endpoint: ep)

      # A connection holds no credentials: Pair needs a record.
      assert {:error, %Error{reason: :invalid_option}} = Lockdown.pair(conn)

      assert {:ok, %{"Request" => "Pair", "EscrowBag" => _}} =
               Lockdown.pair(conn, pair_record: stored_with_secrets)

      refute {:read_pair_record, "UDID-PAIR-12"} in MockUsbmuxd.events(mock)

      # ValidatePair and Unpair look the record up when none is given.
      assert :ok == Lockdown.validate_pair(conn)
      assert {:read_pair_record, "UDID-PAIR-12"} in MockUsbmuxd.events(mock)
      assert :ok == Lockdown.unpair(conn, pair_record: stored_with_secrets)

      # A session uses the record it authenticated with.
      MockUsbmuxd.clear_events(mock)
      {:ok, session} = Lockdown.start_session(conn, pair_record: stored_with_secrets)
      assert {:ok, %{"Request" => "Pair"}} = Lockdown.pair(session)
      assert :ok == Lockdown.validate_pair(session)
      assert :ok == Lockdown.unpair(session)
      refute {:read_pair_record, "UDID-PAIR-12"} in MockUsbmuxd.events(mock)
      assert :ok = Lockdown.close(session)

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

      {:ok, err_conn} = Lockdown.connect("UDID-PAIR-12", endpoint: err_ep)

      assert {:error, %Error{reason: :lockdown_error, detail: "PasswordProtected"}} =
               Lockdown.pair(err_conn, pair_record: stored_with_secrets)

      assert {:error, %Error{reason: :lockdown_error, detail: "InvalidHostID"}} =
               Lockdown.validate_pair(err_conn)

      assert :ok == Lockdown.unpair(err_conn)
      assert :ok = Lockdown.close(err_conn)
    end

    test "returns structured errors for a missing pair record and untrusted TLS", %{tls: tls} do
      dev = %{id: 13, udid: "UDID-ERR-13", connection_type: "USB"}

      {mock, ep} =
        start_mock(
          devices: [dev],
          pair_records: %{},
          server_ssl_opts: tls.untrusted_server_ssl_opts
        )

      {:ok, conn} = Lockdown.connect("UDID-ERR-13", endpoint: ep)

      # Nothing was sent, so the connection is still usable.
      assert {:error, %Error{reason: :pair_record_not_found, detail: "UDID-ERR-13"}} =
               Lockdown.start_session(conn)

      assert {:error, %Error{reason: :invalid_pair_record}} =
               Lockdown.start_session(conn, pair_record: %{"HostID" => "only"})

      refute "StartSession" in lockdown_requests(mock)
      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(conn)

      # An untrusted server certificate fails the handshake and closes the socket.
      capture_log(fn ->
        assert {:error, %Error{reason: :tls_failed}} =
                 Lockdown.start_session(conn, pair_record: tls.pair_record)
      end)

      assert {:error, %Error{reason: :closed}} = Lockdown.query_type(conn)
    end

    test "start_session rejects a conflicting route before sending" do
      %{conn: conn, id: id} = scripted_device([])
      other = start_supervised!({FakeTransport, []}, id: make_ref())

      assert_raise ArgumentError, ~r/invalid :endpoint option/, fn ->
        Lockdown.start_session(conn, pair_record: @record, endpoint: other)
      end

      refute_received {:fake_transport_sent, ^id, _}
    end

    test "PIDs, names and other terms are not targets" do
      for target <- [self(), :lockdown, {:via, Registry, :name}, nil, %{}, %Device{id: 1}] do
        for call <- [
              &Lockdown.query_type/1,
              &Lockdown.get_value/1,
              &Lockdown.start_session/1,
              &Lockdown.stop_session/1,
              &Lockdown.pair/1,
              &Lockdown.validate_pair/1,
              &Lockdown.unpair/1,
              &Lockdown.close/1,
              &Lockdown.start_service(&1, "svc")
            ] do
          assert_raise ArgumentError, "invalid target", fn -> call.(target) end
        end
      end
    end
  end

  describe "request outcomes" do
    test "a rejected StartSession leaves the connection usable for pair and retry" do
      %{conn: conn, id: id} =
        scripted_device([
          {:reply, %{"Error" => "InvalidHostID"}},
          {:reply, %{"EscrowBag" => "bag"}},
          @session_reply,
          @type_reply
        ])

      record = Map.put(@record, "HostCertificate", "cert")

      assert {:error, %Error{reason: :lockdown_error, detail: "InvalidHostID"}} =
               Lockdown.start_session(conn, pair_record: record)

      assert {:ok, %{"EscrowBag" => "bag"}} = Lockdown.pair(conn, pair_record: record)
      assert {:ok, session} = Lockdown.start_session(conn, pair_record: record)
      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(session)

      assert_received {:device_request, %{"Request" => "StartSession", "HostID" => "host"}}
      assert_received {:device_request, %{"Request" => "Pair", "PairRecord" => wire_record}}
      assert wire_record == record
      assert_received {:device_request, %{"Request" => "StartSession", "SystemBUID" => "buid"}}
      assert_received {:device_request, %{"Request" => "QueryType"}}
      refute_closed(id)
    end

    test "a device error or an unexpected reply leaves the value usable" do
      %{session: session, id: id} =
        scripted_session([
          {:reply, %{"Error" => "InvalidService"}},
          {:reply, %{"Unexpected" => true}},
          {:reply, %{"Port" => 0}},
          {:reply, %{"Error" => "MissingValue"}},
          @type_reply
        ])

      assert {:error, %Error{reason: :lockdown_error, detail: "InvalidService"}} =
               Lockdown.start_service(session, "nope")

      for _ <- 1..2 do
        assert {:error, %Error{reason: :invalid_frame, detail: :unexpected_lockdown_response}} =
                 Lockdown.start_service(session, "svc")
      end

      assert {:error, %Error{reason: :lockdown_error, detail: "MissingValue"}} =
               Lockdown.get_value(session, key: "Nope")

      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(session)
      refute_closed(id)
    end

    test "a timeout once the request is written closes the socket" do
      %{conn: conn, id: id} = scripted_device([:silent], transport: RaisingTransport)
      Deadline.put_now(0)
      Process.put(RaisingTransport, {:timeout_on_recv, "QueryType"})

      assert {:error, %Error{reason: :timeout}} = Lockdown.query_type(conn, timeout: 5_000)
      assert_received {:device_request, %{"Request" => "QueryType"}}
      assert_received {:fake_transport_closed, ^id}
      assert {:error, %Error{reason: :closed}} = Lockdown.query_type(conn)
    after
      Deadline.clear_now()
      Process.delete(RaisingTransport)
    end

    test "a reply that arrives after the deadline is a timeout and closes the socket" do
      %{conn: conn, id: id} = scripted_device([@type_reply], transport: RaisingTransport)
      Deadline.put_now(0)
      Process.put(RaisingTransport, {:expire_after_recv, 5_000})

      assert {:error, %Error{reason: :timeout}} = Lockdown.query_type(conn, timeout: 5_000)
      assert_received {:device_request, %{"Request" => "QueryType"}}
      assert_received {:reply_received, _size}
      assert_received {:close_timeout, 0}
      assert_received {:fake_transport_closed, ^id}
      assert {:error, %Error{reason: :closed}} = Lockdown.query_type(conn)
    after
      Deadline.clear_now()
      Process.delete(RaisingTransport)
    end

    test "a send that returns after the deadline is a timeout and closes the socket" do
      %{conn: conn, id: id} = scripted_device([:silent], transport: RaisingTransport)
      Deadline.put_now(0)
      Process.put(RaisingTransport, {:expire_after_send, 5_000})

      assert {:error, %Error{reason: :timeout}} = Lockdown.query_type(conn, timeout: 5_000)
      assert_received {:fake_transport_sent, ^id, _frame}
      assert_received {:close_timeout, 0}
      assert_received {:fake_transport_closed, ^id}
      assert {:error, %Error{reason: :closed}} = Lockdown.query_type(conn)
    after
      Deadline.clear_now()
      Process.delete(RaisingTransport)
    end

    test "a reply nobody asked for closes the socket instead of answering the next request" do
      {:ok, frame} = LengthFrame.encode_plist(%{"Value" => "first"})
      frame = IO.iodata_to_binary(frame)
      %{session: session, id: id} = scripted_session([{:raw, frame <> frame}])

      assert {:ok, "first"} = Lockdown.get_value(session, key: "A")

      assert {:error, %Error{reason: :invalid_frame, detail: :unexpected_unsolicited_data}} =
               Lockdown.get_value(session, key: "B")

      assert_received {:fake_transport_closed, ^id}
      assert {:error, %Error{reason: :closed}} = Lockdown.query_type(session)
    end

    test "an expired setup budget contacts nothing" do
      endpoint = start_supervised!({FakeTransport, notify: self()}, id: make_ref())
      opts = [transport: FakeTransport, endpoint: endpoint, timeout: 0]

      assert {:error, %Error{reason: :timeout}} = Lockdown.connect(%Device{id: 8}, opts)
      refute_received {:fake_transport_connected, _id}

      %{conn: conn, id: id} = scripted_device([@type_reply])
      assert {:error, %Error{reason: :timeout}} = Lockdown.start_session(conn, timeout: 0)
      refute_received {:fake_transport_connected, _other}
      refute_closed(id)
      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(conn)
    end

    test "a hand-built device takes the route it was reached by" do
      %{conn: conn, endpoint: endpoint} = scripted_device([])

      assert %Device{id: 8, origin: %{endpoint: ^endpoint, transport: FakeTransport}} =
               Conn.device(conn)
    end

    test "a closed connection reports :closed before any pair record lookup" do
      %{conn: conn} = scripted_device([])
      :ok = Lockdown.close(conn)

      assert {:error, %Error{reason: :closed}} = Lockdown.start_session(conn)
      assert {:error, %Error{reason: :closed}} = Lockdown.validate_pair(conn)
      assert {:error, %Error{reason: :closed}} = Lockdown.unpair(conn)
    end

    test "a timeout that expires before anything is written leaves the value usable" do
      %{conn: conn, id: id} = scripted_device([@type_reply])

      assert {:error, %Error{reason: :timeout}} = Lockdown.query_type(conn, timeout: 0)
      refute_received {:fake_transport_sent, ^id, _}
      refute_closed(id)
      assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(conn)
    end

    test "a peer close or transport error closes the socket" do
      for {step, reason} <- [{:close, :closed}, {{:error, :econnreset}, :transport_error}] do
        %{session: session} = scripted_session([step])

        # The fake drops such a connection itself, so reuse is the evidence.
        assert {:error, %Error{reason: ^reason}} = Lockdown.get_value(session)
        assert {:error, %Error{reason: :closed}} = Lockdown.query_type(session)
      end
    end

    test "a malformed or oversized frame closes the socket" do
      {:ok, large} = LengthFrame.encode_plist(%{"Type" => String.duplicate("x", 4_096)})

      for {bytes, detail} <- [
            {<<0, 0, 0, 3, "abc">>, nil},
            {large, :frame_too_large}
          ] do
        %{conn: conn, id: id} = scripted_device([{:raw, bytes}], max_frame_size: 1_024)

        assert {:error, %Error{reason: :invalid_frame} = error} = Lockdown.query_type(conn)
        if detail, do: assert(error.detail == detail)
        assert_received {:fake_transport_closed, ^id}
        assert {:error, %Error{reason: :closed}} = Lockdown.query_type(conn)
      end
    end

    test "a raising transport closes the socket and re-raises" do
      %{conn: conn, id: id} = scripted_device([@type_reply], transport: RaisingTransport)
      Process.put(RaisingTransport, :raise)

      assert_raise RuntimeError, "recv failed", fn -> Lockdown.query_type(conn) end
      assert_received {:fake_transport_closed, ^id}
    after
      Process.delete(RaisingTransport)
    end

    test "stop_session closes the socket whatever the outcome" do
      for {step, expected} <- [
            {{:reply, %{}}, :ok},
            {{:reply, %{"Error" => "SessionInactive"}}, {:error, :lockdown_error}},
            {:close, {:error, :closed}}
          ] do
        %{session: session, id: id} = scripted_session([step])

        case {Lockdown.stop_session(session), expected} do
          {:ok, :ok} -> :ok
          {{:error, %Error{reason: reason}}, {:error, reason}} -> :ok
        end

        assert_received {:device_request, %{"Request" => "StopSession", "SessionID" => "sid"}}
        # The fake drops a connection its peer closed, so there is nothing left to report.
        if step != :close, do: assert_received({:fake_transport_closed, ^id})
        assert {:error, %Error{reason: :closed}} = Lockdown.query_type(session)
      end

      # Not even sent: the socket still closes.
      %{session: session, id: id} = scripted_session([])
      assert {:error, %Error{reason: :timeout}} = Lockdown.stop_session(session, timeout: 0)
      refute_received {:device_request, %{"Request" => "StopSession"}}
      assert_received {:fake_transport_closed, ^id}

      # Sent, then times out waiting for a reply: the socket still closes.
      %{session: session, id: id} = scripted_session([:silent], transport: RaisingTransport)
      Deadline.put_now(0)
      Process.put(RaisingTransport, {:timeout_on_recv, "StopSession"})

      assert {:error, %Error{reason: :timeout}} = Lockdown.stop_session(session, timeout: 5_000)
      assert_received {:device_request, %{"Request" => "StopSession", "SessionID" => "sid"}}
      assert_received {:fake_transport_closed, ^id}
      assert {:error, %Error{reason: :closed}} = Lockdown.query_type(session)
    after
      Deadline.clear_now()
      Process.delete(RaisingTransport)
    end

    test "close defaults to 50 ms and passes explicit timeouts to the transport" do
      %{conn: conn} = scripted_device([], transport: RaisingTransport)

      assert_raise ArgumentError, fn -> Lockdown.close(conn, -1) end
      assert :ok = Lockdown.close(conn)
      assert_received {:close_timeout, 50}
      assert :ok = Lockdown.close(conn, 20)
      assert_received {:close_timeout, 20}
    end

    test "close/1 sends nothing and is idempotent" do
      %{session: session, id: id} = scripted_session([])

      assert :ok = Lockdown.close(session)
      assert_received {:fake_transport_closed, ^id}
      assert :ok = Lockdown.close(session)
      refute_received {:device_request, _}
      assert {:error, %Error{reason: :closed}} = Lockdown.start_service(session, "svc")
    end

    test "a TLS session upgrades the socket with the pair record" do
      %{conn: conn, id: id} =
        scripted_device([
          {:reply, %{"SessionID" => "sid", "EnableSessionSSL" => true}},
          {:reply, %{"Port" => 1_234, "EnableServiceSSL" => true}}
        ])

      assert {:ok, session} = Lockdown.start_session(conn, pair_record: @record)
      assert_received {:fake_transport_tls_upgraded, ^id, @record}
      assert {:ok, %{port: 1_234, ssl?: true}} = Lockdown.start_service(session, "svc")
      refute_closed(id)
    end

    test "a failed TLS upgrade fails StartSession and closes the socket" do
      %{conn: conn, endpoint: endpoint} =
        scripted_device([{:reply, %{"SessionID" => "sid", "EnableSessionSSL" => true}}])

      :ok = FakeTransport.set_tls_result(endpoint, {:error, :handshake_failure})

      assert {:error, %Error{reason: :tls_failed, detail: :handshake_failure}} =
               Lockdown.start_session(conn, pair_record: @record)

      # The fake drops the connection itself when the handshake fails.
      assert {:error, %Error{reason: :closed}} = Lockdown.query_type(conn)
    end

    test "a TLS upgrade that completes after the deadline is a timeout and closes the socket" do
      %{conn: conn, id: id} =
        scripted_device(
          [{:reply, %{"SessionID" => "sid", "EnableSessionSSL" => true}}],
          transport: RaisingTransport
        )

      Deadline.put_now(0)
      Process.put(RaisingTransport, {:expire_after_upgrade_tls, 5_000})

      assert {:error, %Error{reason: :timeout}} =
               Lockdown.start_session(conn, pair_record: @record, timeout: 5_000)

      assert_received {:fake_transport_tls_upgraded, ^id, @record}
      assert_received {:close_timeout, 0}
      assert_received {:fake_transport_closed, ^id}
      assert {:error, %Error{reason: :closed}} = Lockdown.query_type(conn)
    after
      Deadline.clear_now()
      Process.delete(RaisingTransport)
    end

    test "a TLS upgrade error reported after the deadline is a timeout and closes the socket" do
      %{conn: conn, id: id} =
        scripted_device(
          [{:reply, %{"SessionID" => "sid", "EnableSessionSSL" => true}}],
          transport: RaisingTransport
        )

      Deadline.put_now(0)
      Process.put(RaisingTransport, {:expire_with_tls_error, :handshake_failure, 5_000})

      assert {:error, %Error{reason: :timeout}} =
               Lockdown.start_session(conn, pair_record: @record, timeout: 5_000)

      assert_received {:upgrade_tls_called, 5_000}
      assert_received {:close_timeout, 0}
      assert_received {:fake_transport_closed, ^id}
      assert {:error, %Error{reason: :closed}} = Lockdown.query_type(conn)
    after
      Deadline.clear_now()
      Process.delete(RaisingTransport)
    end
  end

  describe "credentials" do
    test "a session never prints its pair record", %{tls: tls} do
      marker = "synthetic-private-key"
      record = Map.put(tls.pair_record_map, "EscrowBag", marker)
      %{conn: conn} = scripted_device([@session_reply])
      {:ok, session} = Lockdown.start_session(conn, pair_record: record)

      for opts <- [[], [pretty: true, limit: :infinity, printable_limit: :infinity]] do
        assert inspect(session, opts) == "#Cordial.Session<aa>"
        assert inspect(conn, opts) == "#Cordial.Lockdown.Conn<aa>"
      end

      formatted =
        try do
          Lockdown.start_service(session, :not_a_service_name)
        rescue
          error ->
            {blamed, stacktrace} = Exception.blame(:error, error, __STACKTRACE__)
            Exception.format(:error, blamed, stacktrace)
        end

      assert formatted =~ "FunctionClauseError"
      assert formatted =~ "#Cordial.Session<aa>"
      refute formatted =~ marker
    end
  end
end
