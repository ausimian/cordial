defmodule Cordial.Transport.SocketTest do
  use ExUnit.Case, async: true

  import ExUnit.CaptureLog

  alias Cordial.Codec.Length, as: LengthCodec
  alias Cordial.Error
  alias Cordial.Server.LockdownConn
  alias Cordial.Transport.{PairRecord, Socket}
  alias Cordial.Wire.LengthFrame

  setup_all do
    {:ok, tls: tls_materials()}
  end

  defp unix_socket_path do
    path = Path.join("/tmp", "cordial_sock_#{System.unique_integer([:positive])}.sock")
    File.rm(path)
    on_exit(fn -> File.rm(path) end)
    path
  end

  defp assert_raw_passive_binary(opts) do
    assert Keyword.fetch!(opts, :mode) == :binary
    assert Keyword.fetch!(opts, :active) == false
    assert Keyword.fetch!(opts, :packet) in [:raw, 0]
  end

  defp listen_unix do
    path = unix_socket_path()

    {:ok, listen} =
      :gen_tcp.listen(0, [:binary, {:ifaddr, {:local, path}}, {:active, false}, {:packet, :raw}])

    on_exit(fn -> :gen_tcp.close(listen) end)
    {listen, path}
  end

  defp listen_tcp do
    {:ok, listen} =
      :gen_tcp.listen(0, [:binary, {:ip, {127, 0, 0, 1}}, {:active, false}, {:packet, :raw}])

    {:ok, port} = :inet.port(listen)
    on_exit(fn -> :gen_tcp.close(listen) end)
    {listen, port}
  end

  defp tls_materials do
    root = :public_key.pkix_test_root_cert("Cordial Test Root", key: {:rsa, 2048, 65537})
    other_root = :public_key.pkix_test_root_cert("Untrusted Root", key: {:rsa, 2048, 65537})

    conf =
      :public_key.pkix_test_data(%{
        server_chain: %{root: root, intermediates: [], peer: [key: {:rsa, 2048, 65537}]},
        client_chain: %{root: root, intermediates: [], peer: [key: {:rsa, 2048, 65537}]}
      })

    untrusted_conf =
      :public_key.pkix_test_data(%{
        server_chain: %{root: other_root, intermediates: [], peer: [key: {:rsa, 2048, 65537}]},
        client_chain: %{root: root, intermediates: [], peer: [key: {:rsa, 2048, 65537}]}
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
      "HostID" => "HOST-UUID-TEST",
      "SystemBUID" => "BUID-UUID-TEST"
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

  describe "Unix domain socket transport" do
    test "connects in raw passive binary mode and supports send/recv, timeout, and mid-read close" do
      {listen, path} = listen_unix()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          {:ok, "ping!"} = :gen_tcp.recv(peer, 5, 5_000)
          :ok = :gen_tcp.send(peer, "pong12")
          {:ok, "more"} = :gen_tcp.recv(peer, 4, 5_000)
          :ok = :gen_tcp.send(peer, "ab")
          :gen_tcp.close(peer)
        end)

      assert {:ok, %Socket{mode: :tcp, socket: raw_sock} = sock} =
               Socket.connect({:local, path})

      refute Socket.tls?(sock)

      assert {:ok, opts} = :inet.getopts(raw_sock, [:mode, :active, :packet])
      assert_raw_passive_binary(opts)

      # Passive recv timeout before peer sends anything
      assert {:error, %Error{reason: :timeout}} = Socket.recv(sock, 0, 20)

      # send/2 accepts iodata
      assert :ok == Socket.send(sock, ["pi", ?n, "g!"])
      assert {:ok, "pong"} == Socket.recv(sock, 4, 5_000)
      assert {:ok, "12"} == Socket.recv(sock, 0, 5_000)

      # Exact length recv returns :closed if peer closes after sending fewer bytes
      assert :ok == Socket.send(sock, "more")
      assert {:error, %Error{reason: :closed}} = Socket.recv(sock, 5, 5_000)

      assert :ok == Socket.close(sock)
      assert :ok == Socket.close(sock)
      Task.await(server, 5_000)
    end

    test "supports setopts, controlling_process, and handle_msg normalization" do
      {listen, path} = listen_unix()
      parent = self()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          :ok = :gen_tcp.send(peer, "first")
          receive do: (:send_second -> :ok)
          :ok = :gen_tcp.send(peer, "second")
          :gen_tcp.close(peer)
        end)

      {:ok, sock} = Socket.connect({:local, path})

      # Reject options that would break raw binary framing, delivery shape, or trigger :tcp_passive
      assert {:error, %Error{reason: :invalid_option}} = Socket.setopts(sock, [:list])
      assert {:error, %Error{reason: :invalid_option}} = Socket.setopts(sock, mode: :list)
      assert {:error, %Error{reason: :invalid_option}} = Socket.setopts(sock, packet: 4)
      assert {:error, %Error{reason: :invalid_option}} = Socket.setopts(sock, active: 2)
      assert {:error, %Error{reason: :invalid_option}} = Socket.setopts(sock, header: 2)
      assert {:error, %Error{reason: :invalid_option}} = Socket.setopts(sock, deliver: :port)

      assert {:error, %Error{reason: :invalid_option}} =
               Socket.setopts(sock, [{:active, false} | :bad])

      assert :ok == Socket.setopts(sock, header: 0, deliver: :term)

      assert :ok == Socket.setopts(sock, active: :once)

      assert_receive msg, 5_000
      assert {:data, "first"} == Socket.handle_msg(msg, sock)
      assert :ignore == Socket.handle_msg({:tcp, make_ref(), "other"}, sock)
      assert :ignore == Socket.handle_msg({:ssl, sock.socket, "wrong-mode"}, sock)

      assert {:error, %Error{reason: :transport_error, detail: :econnreset}} ==
               Socket.handle_msg({:tcp_error, sock.socket, :econnreset}, sock)

      # Hand socket ownership to another process
      receiver =
        spawn_link(fn ->
          receive do
            {:take, handed_sock} ->
              :ok = Socket.setopts(handed_sock, active: true)
              send(parent, :armed)

              receive do
                m1 -> send(parent, {:ev1, Socket.handle_msg(m1, handed_sock)})
              end

              receive do
                m2 -> send(parent, {:ev2, Socket.handle_msg(m2, handed_sock)})
              end
          end
        end)

      assert :ok == Socket.controlling_process(sock, receiver)
      send(receiver, {:take, sock})
      assert_receive :armed, 5_000

      send(server.pid, :send_second)
      assert_receive {:ev1, {:data, "second"}}, 5_000
      assert_receive {:ev2, :closed}, 5_000

      assert :ok == Socket.close(sock)
      Task.await(server, 5_000)
    end
  end

  describe "TCP transport" do
    test "connects via string, charlist, and IP tuple hosts in raw passive binary mode" do
      {listen, port} = listen_tcp()

      server =
        Task.async(fn ->
          for _ <- 1..3 do
            {:ok, peer} = :gen_tcp.accept(listen, 5_000)
            {:ok, "hi"} = :gen_tcp.recv(peer, 2, 5_000)
            :ok = :gen_tcp.send(peer, "ok")
            :gen_tcp.close(peer)
          end
        end)

      for host <- ["127.0.0.1", ~c"127.0.0.1", {127, 0, 0, 1}] do
        assert {:ok, %Socket{mode: :tcp, socket: raw_sock} = sock} =
                 Socket.connect({:tcp, host, port})

        assert {:ok, opts} = :inet.getopts(raw_sock, [:mode, :active, :packet])
        assert_raw_passive_binary(opts)

        assert :ok == Socket.send(sock, "hi")
        assert {:ok, "ok"} == Socket.recv(sock, 2, 5_000)
        assert :ok == Socket.close(sock)
      end

      Task.await(server, 5_000)
    end

    test "connects to textual IPv6 addresses and IPv6 tuples" do
      case :gen_tcp.listen(0, [
             :binary,
             :inet6,
             {:ip, {0, 0, 0, 0, 0, 0, 0, 1}},
             {:active, false},
             {:packet, :raw}
           ]) do
        {:ok, listen} ->
          on_exit(fn -> :gen_tcp.close(listen) end)
          {:ok, port} = :inet.port(listen)

          server =
            Task.async(fn ->
              for _ <- 1..3 do
                {:ok, peer} = :gen_tcp.accept(listen, 5_000)
                {:ok, "v6"} = :gen_tcp.recv(peer, 2, 5_000)
                :ok = :gen_tcp.send(peer, "ok")
                :gen_tcp.close(peer)
              end
            end)

          for host <- ["::1", ~c"::1", {0, 0, 0, 0, 0, 0, 0, 1}] do
            assert {:ok, %Socket{mode: :tcp} = sock} = Socket.connect({:tcp, host, port})
            assert :ok == Socket.send(sock, "v6")
            assert {:ok, "ok"} == Socket.recv(sock, 2, 5_000)
            assert :ok == Socket.close(sock)
          end

          Task.await(server, 5_000)

        {:error, _no_ipv6} ->
          :ok
      end
    end
  end

  describe "mid-stream TLS upgrade" do
    test "upgrades Unix socket with PairRecord, enforces raw passive binary mode, and normalizes :ssl messages",
         %{tls: m} do
      {listen, path} = listen_unix()
      parent = self()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          {:ok, "STARTTLS"} = :gen_tcp.recv(peer, 8, 5_000)
          :ok = :gen_tcp.send(peer, "READY")

          {:ok, tls_peer} = :ssl.handshake(peer, m.server_ssl_opts, 5_000)
          {:ok, "secret"} = :ssl.recv(tls_peer, 6, 5_000)
          :ok = :ssl.send(tls_peer, "reply")
          receive do: (:send_active -> :ok)
          :ok = :ssl.send(tls_peer, "pushed")
          :ssl.close(tls_peer)
        end)

      {:ok, plain_sock} = Socket.connect({:local, path})
      assert :ok == Socket.send(plain_sock, "STARTTLS")
      assert {:ok, "READY"} == Socket.recv(plain_sock, 5, 5_000)

      # Even if the TCP socket was armed active before upgrade, upgrade_tls restores passive raw binary
      assert :ok == Socket.setopts(plain_sock, active: :once)

      assert {:ok, %Socket{mode: :ssl, socket: raw_ssl} = tls_sock} =
               Socket.upgrade_tls(plain_sock, m.pair_record_map)

      assert Socket.tls?(tls_sock)

      assert {:ok, opts} = :ssl.getopts(raw_ssl, [:mode, :active, :packet])
      assert_raw_passive_binary(opts)

      # Re-upgrading an already-TLS socket fails cleanly
      assert {:error, %Error{reason: :tls_failed, detail: :already_tls}} =
               Socket.upgrade_tls(tls_sock, m.pair_record)

      assert :ok == Socket.send(tls_sock, "secret")
      assert {:ok, "reply"} == Socket.recv(tls_sock, 5, 5_000)

      assert {:error, %Error{reason: :transport_error, detail: :etimedout}} ==
               Socket.handle_msg({:ssl_error, raw_ssl, :etimedout}, tls_sock)

      assert :ignore == Socket.handle_msg({:tcp, plain_sock.socket, "stale"}, tls_sock)

      receiver =
        spawn_link(fn ->
          receive do
            {:take, handed} ->
              :ok = Socket.setopts(handed, active: :once)
              send(parent, :ssl_armed)

              receive do
                m1 -> send(parent, {:ssl_ev1, Socket.handle_msg(m1, handed)})
              end

              :ok = Socket.setopts(handed, active: :once)

              receive do
                m2 -> send(parent, {:ssl_ev2, Socket.handle_msg(m2, handed)})
              end
          end
        end)

      assert :ok == Socket.controlling_process(tls_sock, receiver)
      send(receiver, {:take, tls_sock})
      assert_receive :ssl_armed, 5_000

      send(server.pid, :send_active)
      assert_receive {:ssl_ev1, {:data, "pushed"}}, 5_000
      assert_receive {:ssl_ev2, :closed}, 5_000

      assert :ok == Socket.close(tls_sock)
      assert :ok == Socket.close(tls_sock)
      Task.await(server, 5_000)
    end

    test "enforces raw passive binary mode even when prepared :ssl options override mode/active/packet",
         %{tls: m} do
      {listen, port} = listen_tcp()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          {:ok, tls_peer} = :ssl.handshake(peer, m.server_ssl_opts, 5_000)
          :ok = :ssl.send(tls_peer, <<0, 0, 0, 4, "test">>)
          :ssl.close(tls_peer)
        end)

      {:ok, plain_sock} = Socket.connect({:tcp, "127.0.0.1", port})
      {:ok, ssl_opts} = PairRecord.ssl_options(m.pair_record)
      noisy_opts = [:list, active: true, packet: 4, header: 2, deliver: :port] ++ ssl_opts

      assert {:ok, %Socket{mode: :ssl, socket: raw_ssl} = tls_sock} =
               Socket.upgrade_tls(plain_sock, noisy_opts)

      assert {:ok, opts} = :ssl.getopts(raw_ssl, [:mode, :active, :packet, :header])
      assert_raw_passive_binary(opts)
      assert Keyword.fetch!(opts, :header) == 0

      assert {:ok, <<0, 0, 0, 4, "test">>} == Socket.recv(tls_sock, 8, 5_000)
      assert :ok == Socket.close(tls_sock)
      Task.await(server, 5_000)
    end

    test "rejects paused TLS handshakes and redacts credentials from malformed option errors", %{
      tls: m
    } do
      {listen, path} = listen_unix()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          receive do: (:close -> :gen_tcp.close(peer))
        end)

      {:ok, plain_sock} = Socket.connect({:local, path})
      {:ok, ssl_opts} = PairRecord.ssl_options(m.pair_record)

      assert {:error, %Error{reason: :tls_failed, detail: {:unsupported_option, :handshake}}} =
               Socket.upgrade_tls(plain_sock, [{:handshake, :hello} | ssl_opts])

      secret = "super-secret-passphrase"

      assert {:error, %Error{reason: :tls_failed, detail: {:invalid_ssl_option, 1}} = err} =
               Socket.upgrade_tls(plain_sock, [{:password, secret}, 123])

      refute String.contains?(Exception.message(err), secret)

      assert {:error,
              %Error{reason: :tls_failed, detail: {:invalid_ssl_option, 1}} = improper_err} =
               Socket.upgrade_tls(plain_sock, [{:password, secret} | :bad_tail])

      refute String.contains?(Exception.message(improper_err), secret)

      # OTP option-validation errors redact sensitive option values
      assert {:error,
              %Error{reason: :tls_failed, detail: {:options, {:key, :redacted}}} = key_err} =
               Socket.upgrade_tls(plain_sock, verify: :verify_none, key: secret)

      refute String.contains?(Exception.message(key_err), secret)

      assert {:error,
              %Error{reason: :tls_failed, detail: {:options, {:password, :redacted}}} = pw_err} =
               Socket.upgrade_tls(plain_sock, verify: :verify_none, password: :secret_pw_atom)

      refute String.contains?(Exception.message(pw_err), "secret_pw_atom")

      assert {:error,
              %Error{reason: :tls_failed, detail: {:options, {:srp_identity, :redacted}}} =
                srp_err} =
               Socket.upgrade_tls(plain_sock,
                 verify: :verify_none,
                 srp_identity: {"srp-user", secret}
               )

      refute String.contains?(Exception.message(srp_err), secret)

      assert {:error,
              %Error{reason: :tls_failed, detail: {:options, {:use_ticket, :redacted}}} =
                ticket_err} =
               Socket.upgrade_tls(plain_sock, verify: :verify_none, use_ticket: secret)

      refute String.contains?(Exception.message(ticket_err), secret)

      assert {:error,
              %Error{
                reason: :tls_failed,
                detail: {:options, :incompatible, ticket_opts}
              } = ticket_incompat_err} =
               Socket.upgrade_tls(plain_sock, verify: :verify_none, use_ticket: [secret])

      assert {:use_ticket, :redacted} in ticket_opts
      refute String.contains?(Exception.message(ticket_incompat_err), secret)

      # OTP option-validation exceptions (e.g. :badmap on certs_keys) return structured errors
      assert {:error, %Error{reason: :tls_failed, detail: :invalid_ssl_options} = badmap_err} =
               Socket.upgrade_tls(plain_sock, verify: :verify_none, certs_keys: [:not_a_map])

      refute String.contains?(Exception.message(badmap_err), "not_a_map")

      assert :ok == Socket.close(plain_sock)
      send(server.pid, :close)
      Task.await(server, 5_000)
    end

    test "rejects untrusted server certificate against pair record RootCertificate", %{tls: m} do
      {listen, path} = listen_unix()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          _ = :ssl.handshake(peer, m.untrusted_server_ssl_opts, 5_000)
        end)

      {:ok, plain_sock} = Socket.connect({:local, path})

      capture_log(fn ->
        assert {:error, %Error{reason: :tls_failed}} =
                 Socket.upgrade_tls(plain_sock, m.pair_record)

        Task.await(server, 5_000)
      end)

      assert :ok == Socket.close(plain_sock)
    end
  end

  describe "LockdownConn integration over Unix socket + TLS upgrade" do
    test "drives QueryType -> StartSession (TLS upgrade) -> StartService -> StopSession", %{
      tls: m
    } do
      {listen, path} = listen_unix()

      recv_frame = fn recv_fn, sock ->
        {:ok, <<len::unsigned-big-32>>} = recv_fn.(sock, 4, 5_000)
        {:ok, payload} = recv_fn.(sock, len, 5_000)
        {:ok, msg} = LengthFrame.decode_raw_plist(payload)
        msg
      end

      send_frame = fn send_fn, sock, map ->
        {:ok, bin} = LengthFrame.encode_plist(map)
        :ok = send_fn.(sock, bin)
      end

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)

          %{"Request" => "QueryType"} = recv_frame.(&:gen_tcp.recv/3, peer)
          send_frame.(&:gen_tcp.send/2, peer, %{"Type" => "com.apple.mobile.lockdown"})

          %{
            "Request" => "StartSession",
            "HostID" => "HOST-UUID-TEST",
            "SystemBUID" => "BUID-UUID-TEST"
          } = recv_frame.(&:gen_tcp.recv/3, peer)

          send_frame.(&:gen_tcp.send/2, peer, %{
            "SessionID" => "sess-42",
            "EnableSessionSSL" => true
          })

          {:ok, tls_peer} = :ssl.handshake(peer, m.server_ssl_opts, 5_000)

          %{"Request" => "StartService", "Service" => "com.apple.syslog_relay"} =
            recv_frame.(&:ssl.recv/3, tls_peer)

          send_frame.(&:ssl.send/2, tls_peer, %{
            "Port" => 54_321,
            "EnableServiceSSL" => false
          })

          %{"Request" => "StopSession", "SessionID" => "sess-42"} =
            recv_frame.(&:ssl.recv/3, tls_peer)

          send_frame.(&:ssl.send/2, tls_peer, %{})
          :ssl.close(tls_peer)
        end)

      {:ok, conn} =
        LockdownConn.start_link(
          transport: Socket,
          codec: LengthCodec,
          endpoint: {:local, path}
        )

      assert {:ok, "com.apple.mobile.lockdown"} == LockdownConn.query_type(conn)

      assert :ok ==
               LockdownConn.start_session(
                 conn,
                 m.pair_record.host_id,
                 m.pair_record.system_buid,
                 m.pair_record_map
               )

      assert {:ok, %{port: 54_321, ssl?: false}} ==
               LockdownConn.start_service(conn, "com.apple.syslog_relay")

      assert :ok == LockdownConn.stop_session(conn)
      assert :ok == LockdownConn.stop(conn)

      Task.await(server, 5_000)
    end

    test "preserves underlying SSL error without double-wrapping when LockdownConn TLS upgrade fails",
         %{tls: m} do
      {listen, path} = listen_unix()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          {:ok, <<len::unsigned-big-32>>} = :gen_tcp.recv(peer, 4, 5_000)
          {:ok, _payload} = :gen_tcp.recv(peer, len, 5_000)

          {:ok, bin} =
            LengthFrame.encode_plist(%{"SessionID" => "sess-fail", "EnableSessionSSL" => true})

          :ok = :gen_tcp.send(peer, bin)
          _ = :ssl.handshake(peer, m.untrusted_server_ssl_opts, 5_000)
        end)

      {:ok, conn} =
        LockdownConn.start_link(
          transport: Socket,
          codec: LengthCodec,
          endpoint: {:local, path}
        )

      capture_log(fn ->
        assert {:error, %Error{reason: :tls_failed, detail: detail}} =
                 LockdownConn.start_session(
                   conn,
                   m.pair_record.host_id,
                   m.pair_record.system_buid,
                   m.pair_record_map
                 )

        refute match?(%Error{}, detail)
        assert match?({:tls_alert, {:unknown_ca, _}}, detail)
        Task.await(server, 5_000)
      end)

      assert :ok == LockdownConn.stop(conn)
    end
  end

  describe "validation and error handling" do
    test "returns structured errors for invalid endpoints and non-existent paths" do
      assert {:local, "/var/run/usbmuxd"} == Socket.default_endpoint()

      assert {:error, %Error{reason: :transport_error, detail: :enoent}} =
               Socket.connect(
                 {:local, "/tmp/cordial_missing_#{System.unique_integer([:positive])}.sock"}
               )

      assert {:error, %Error{reason: :transport_error, detail: {:invalid_endpoint, {:local, ""}}}} =
               Socket.connect({:local, ""})

      assert {:error, %Error{reason: :transport_error, detail: :einval}} =
               Socket.connect({:local, "/tmp/" <> String.duplicate("a", 200)})

      assert {:error,
              %Error{
                reason: :transport_error,
                detail: {:invalid_endpoint, {:tcp, "127.0.0.1", 0}}
              }} =
               Socket.connect({:tcp, "127.0.0.1", 0})

      assert {:error,
              %Error{
                reason: :transport_error,
                detail: {:invalid_endpoint, {:tcp, <<0xFF, 0xFE>>, 80}}
              }} = Socket.connect({:tcp, <<0xFF, 0xFE>>, 80})

      assert {:error,
              %Error{
                reason: :transport_error,
                detail: {:invalid_endpoint, {:tcp, [?a | :bad], 80}}
              }} = Socket.connect({:tcp, [?a | :bad], 80})

      assert {:error, %Error{reason: :transport_error, detail: {:invalid_endpoint, :bad}}} =
               Socket.connect(:bad)
    end

    test "returns structured errors for invalid socket handles and bad arguments" do
      assert {:error, %Error{reason: :transport_error, detail: :invalid_socket}} =
               Socket.send(:not_a_socket, "x")

      assert {:error, %Error{reason: :transport_error, detail: :invalid_socket}} =
               Socket.recv(:not_a_socket, 1, 100)

      assert {:error, %Error{reason: :transport_error, detail: :invalid_socket}} =
               Socket.setopts(:not_a_socket, active: false)

      assert {:error, %Error{reason: :transport_error, detail: :invalid_socket}} =
               Socket.controlling_process(:not_a_socket, self())

      assert {:error, %Error{reason: :transport_error, detail: :invalid_socket}} =
               Socket.upgrade_tls(:not_a_socket, [])

      assert :ok == Socket.close(:not_a_socket)
      assert :ignore == Socket.handle_msg({:tcp, :x, "a"}, :not_a_socket)
    end
  end
end
