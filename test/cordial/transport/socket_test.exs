defmodule Cordial.Transport.SocketTest do
  use ExUnit.Case, async: true

  import ExUnit.CaptureLog

  alias Cordial.{Channel, Deadline, Device, Error, Lockdown}
  alias Cordial.Test.Sync
  alias Cordial.Transport.{PairRecord, Socket}
  alias Cordial.Wire.{LengthFrame, MuxFrame}

  setup_all do
    {:ok, tls: tls_materials(), empty_dn_tls: empty_dn_tls_materials()}
  end

  defp unix_socket_path do
    path = Sync.temp_socket_path("cordial_sock")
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

  defp listen_tcp(extra_opts \\ []) do
    {:ok, listen} =
      :gen_tcp.listen(
        0,
        [:binary, {:ip, {127, 0, 0, 1}}, {:active, false}, {:packet, :raw}] ++ extra_opts
      )

    {:ok, port} = :inet.port(listen)
    on_exit(fn -> :gen_tcp.close(listen) end)
    {listen, port}
  end

  defp tls_materials do
    key_opts = [key: {:namedCurve, :secp256r1}, digest: :sha256]
    root = :public_key.pkix_test_root_cert("Cordial Test Root", key_opts)
    other_root = :public_key.pkix_test_root_cert("Untrusted Root", key_opts)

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

  defp empty_dn_tls_materials do
    curve = {:namedCurve, :secp256r1}
    root_key = :public_key.generate_key(curve)
    host_key = :public_key.generate_key(curve)
    device_key = :public_key.generate_key(curve)
    other_key = :public_key.generate_key(curve)

    # Real Apple usbmuxd pair records use empty issuer/subject DNs on Root, Host, and Device certs.
    sig_alg = {:SignatureAlgorithm, {1, 2, 840, 10_045, 4, 3, 2}, :asn1_NOVALUE}
    empty_dn = {:rdnSequence, []}

    ec_spki = fn {:ECPrivateKey, _ver, _priv, params, pub_bytes, _attrs} ->
      {:OTPSubjectPublicKeyInfo, {:PublicKeyAlgorithm, {1, 2, 840, 10_045, 2, 1}, params},
       {:ECPoint, pub_bytes}}
    end

    sign_cert = fn serial, key, signer_key, ca?, subject ->
      exts =
        if ca? do
          [{:Extension, {2, 5, 29, 19}, true, {:BasicConstraints, true, :asn1_NOVALUE}}]
        else
          [
            {:Extension, {2, 5, 29, 19}, true, {:BasicConstraints, false, :asn1_NOVALUE}},
            {:Extension, {2, 5, 29, 15}, true, [:digitalSignature]}
          ]
        end

      tbs =
        {:OTPTBSCertificate, :v3, serial, sig_alg, empty_dn,
         {:Validity, {:utcTime, ~c"250101000000Z"}, {:utcTime, ~c"350101000000Z"}}, subject,
         ec_spki.(key), :asn1_NOVALUE, :asn1_NOVALUE, exts}

      :public_key.pkix_sign(tbs, signer_key)
    end

    root_cert_der = sign_cert.(0, root_key, root_key, true, empty_dn)
    host_cert_der = sign_cert.(0, host_key, root_key, false, empty_dn)
    device_cert_der = sign_cert.(0, device_key, root_key, false, empty_dn)
    other_root_signed_der = sign_cert.(1, other_key, root_key, false, empty_dn)
    untrusted_cert_der = sign_cert.(0, other_key, other_key, false, empty_dn)

    named_root_signed_der =
      sign_cert.(
        2,
        other_key,
        root_key,
        false,
        {:rdnSequence, [[{:AttributeTypeAndValue, {2, 5, 4, 3}, {:utf8String, "other-peer"}}]]}
      )

    host_key_der = :public_key.der_encode(:ECPrivateKey, host_key)
    device_key_der = :public_key.der_encode(:ECPrivateKey, device_key)
    other_key_der = :public_key.der_encode(:ECPrivateKey, other_key)
    root_key_der = :public_key.der_encode(:ECPrivateKey, root_key)

    pair_record_map = %{
      "HostCertificate" =>
        Pealist.Data.new(:public_key.pem_encode([{:Certificate, host_cert_der, :not_encrypted}])),
      "HostPrivateKey" =>
        Pealist.Data.new(:public_key.pem_encode([{:ECPrivateKey, host_key_der, :not_encrypted}])),
      "RootCertificate" =>
        Pealist.Data.new(:public_key.pem_encode([{:Certificate, root_cert_der, :not_encrypted}])),
      "DeviceCertificate" =>
        Pealist.Data.new(
          :public_key.pem_encode([{:Certificate, device_cert_der, :not_encrypted}])
        ),
      "HostID" => "HOST-UUID-APPLE",
      "SystemBUID" => "BUID-UUID-APPLE"
    }

    {:ok, pair_record} = PairRecord.from_map(pair_record_map)

    server_opts = fn cert, key ->
      [cert: cert, key: {:ECPrivateKey, key}, active: false, packet: :raw, mode: :binary]
    end

    %{
      pair_record_map: pair_record_map,
      pair_record: pair_record,
      device_server_ssl_opts: server_opts.(device_cert_der, device_key_der),
      other_root_signed_ssl_opts: server_opts.(other_root_signed_der, other_key_der),
      untrusted_server_ssl_opts: server_opts.(untrusted_cert_der, other_key_der),
      named_root_signed_ssl_opts: server_opts.(named_root_signed_der, other_key_der),
      root_replay_server_ssl_opts: server_opts.(root_cert_der, root_key_der)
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
      for opts <- [
            [:list],
            [mode: :list],
            [packet: 4],
            [active: 2],
            [header: 2],
            [deliver: :port]
          ] do
        assert_raise ArgumentError, fn -> Socket.setopts(sock, opts) end
      end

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

  describe "TLS shutdown" do
    setup %{tls: tls} = context do
      {listen, endpoint} =
        if context[:tcp] do
          {listen, port} = listen_tcp()
          {listen, {:tcp, {127, 0, 0, 1}, port}}
        else
          {listen, path} = listen_unix()
          {listen, {:local, path}}
        end

      parent = self()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          {:ok, tls_peer} = :ssl.handshake(peer, tls.server_ssl_opts, 5_000)
          # Keep OTP from automatically answering the client's close_notify.
          :ok = :inet.setopts(peer, active: false)
          send(parent, :silent)
          receive do: (:close_peer -> :ssl.close(tls_peer, 0))
        end)

      {:ok, plain} = Socket.connect(endpoint)
      {:ok, socket} = Socket.upgrade_tls(plain, tls.pair_record)
      assert_receive :silent, 5_000
      %{socket: socket, server: server}
    end

    for {remaining, expected} <- [{0, 0}, {20, 20}, {100, 50}, {:infinity, 50}] do
      @tag remaining: remaining, expected: expected
      test "bounds TLS shutdown with #{inspect(remaining)} ms remaining", context do
        %{socket: socket, server: server, remaining: remaining, expected: expected} = context

        assert :ok =
                 assert_tls_close(socket, expected, fn ->
                   Socket.close(socket, remaining)
                 end)

        assert {:error, %Error{reason: :closed}} = Socket.recv(socket, 1, 0)
        send(server.pid, :close_peer)
        Task.await(server, 5_000)
      end
    end

    @tag :tcp
    test "Channel.close/1 limits the wait for a silent TCP peer", %{
      socket: socket,
      server: server
    } do
      channel = Channel.new(Socket, socket, true)
      assert :ok = assert_tls_close(socket, 50, fn -> Channel.close(channel) end)
      send(server.pid, :close_peer)
      Task.await(server, 5_000)
    end

    test "a silent peer cannot hold up teardown after a reply timeout", %{
      socket: socket,
      server: server
    } do
      channel = Channel.new(Socket, socket, true)

      # Freeze Deadline so encode_plist preemption under CI contention cannot
      # expire the budget before the request is sent; the real :ssl.recv/3
      # still times out after 100 ms and must close with a 0 ms budget.
      assert {:error, %Error{reason: :timeout, detail: nil}} =
               assert_tls_close(socket, 0, fn ->
                 Deadline.put_now(0)

                 try do
                   Channel.request_plist(channel, %{"Request" => "First"}, 100)
                 after
                   Deadline.clear_now()
                 end
               end)

      assert {:error, %Error{reason: :closed}} = Channel.send(channel, "retry")
      assert {:error, %Error{reason: :closed}} = Channel.recv_plist(channel, 200)

      send(server.pid, :close_peer)
      Task.await(server, 5_000)
    end
  end

  # Trace only this caller to check the exact budget independently of scheduling.
  # The generous outer timeout catches OTP's default five-second wait.
  defp assert_tls_close(%Socket{socket: ssl, transport_socket: tcp}, expected, fun) do
    trace = :trace.session_create(:tls_close, self(), [])

    try do
      :trace.function(trace, {:ssl, :close, 2}, true, [])
      :trace.function(trace, {:gen_tcp, :shutdown, 2}, true, [])
      :trace.function(trace, {:timer, :apply_after, 4}, true, [])

      task =
        Task.async(fn ->
          :trace.process(trace, self(), true, [:call])
          fun.()
        end)

      result = Task.await(task, 2_000)

      if expected == 0 do
        assert_receive {:trace, _, :call, {:gen_tcp, :shutdown, [^tcp, :read]}}, 1_000
      else
        assert_receive {:trace, _, :call,
                        {:timer, :apply_after, [^expected, :gen_tcp, :shutdown, [^tcp, :read]]}},
                       1_000
      end

      assert_receive {:trace, _, :call, {:ssl, :close, [^ssl, ^expected]}}, 1_000
      result
    after
      :trace.session_destroy(trace)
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

      # Re-upgrading an already-TLS socket is a programming error
      assert_raise FunctionClauseError, fn -> Socket.upgrade_tls(tls_sock, m.pair_record) end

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

      assert_raise ArgumentError, ~r/paused TLS handshakes/, fn ->
        Socket.upgrade_tls(plain_sock, [{:handshake, :hello} | ssl_opts])
      end

      secret = "super-secret-passphrase"

      # Malformed option lists raise without echoing option values
      for opts <- [[{:password, secret}, 123], [{:password, secret} | :bad_tail]] do
        err = assert_raise ArgumentError, fn -> Socket.upgrade_tls(plain_sock, opts) end
        assert Exception.message(err) == "invalid :ssl option at index 1"
      end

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
              %Error{reason: :tls_failed, detail: {:options, {:reuse_session, :redacted}}} =
                reuse_err} =
               Socket.upgrade_tls(plain_sock,
                 verify: :verify_none,
                 reuse_session: {secret, :bad}
               )

      refute String.contains?(Exception.message(reuse_err), secret)

      assert {:error,
              %Error{
                reason: :tls_failed,
                detail: {:options, :incompatible, [:reuse_session, {:versions, [:"tlsv1.3"]}]}
              } = reuse_incompat_err} =
               Socket.upgrade_tls(plain_sock,
                 verify: :verify_none,
                 versions: [:"tlsv1.3"],
                 reuse_session: {secret, secret}
               )

      refute String.contains?(Exception.message(reuse_incompat_err), secret)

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

      # OTP option-validation exceptions (e.g. :badmap on certs_keys) are re-raised without
      # the options attached
      badmap_err =
        assert_raise ArgumentError, fn ->
          Socket.upgrade_tls(plain_sock, verify: :verify_none, certs_keys: [:not_a_map])
        end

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

    test "accepts pinned Apple-style empty-DN DeviceCertificate from pair record",
         %{empty_dn_tls: m} do
      {listen, path} = listen_unix()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          {:ok, tls_peer} = :ssl.handshake(peer, m.device_server_ssl_opts, 5_000)
          {:ok, "ping"} = :ssl.recv(tls_peer, 4, 5_000)
          :ok = :ssl.send(tls_peer, "pong")
          :ssl.close(tls_peer)
        end)

      {:ok, plain_sock} = Socket.connect({:local, path})

      assert {:ok, %Socket{mode: :ssl} = tls_sock} =
               Socket.upgrade_tls(plain_sock, m.pair_record_map)

      assert :ok == Socket.send(tls_sock, "ping")
      assert {:ok, "pong"} == Socket.recv(tls_sock, 4, 5_000)
      assert :ok == Socket.close(tls_sock)
      Task.await(server, 5_000)
    end

    test "rejects any non-pinned certificate when empty-DN DeviceCertificate is pinned",
         %{empty_dn_tls: m} do
      cases = [
        {:other_root_signed, m.other_root_signed_ssl_opts},
        {:untrusted, m.untrusted_server_ssl_opts},
        {:named_root_signed, m.named_root_signed_ssl_opts},
        {:root_replay, m.root_replay_server_ssl_opts}
      ]

      for {_label, server_ssl_opts} <- cases do
        {listen, path} = listen_unix()

        server =
          Task.async(fn ->
            {:ok, peer} = :gen_tcp.accept(listen, 5_000)
            _ = :ssl.handshake(peer, server_ssl_opts, 5_000)
          end)

        {:ok, plain_sock} = Socket.connect({:local, path})

        capture_log(fn ->
          assert {:error,
                  %Error{reason: :tls_failed, detail: {:tls_alert, {:bad_certificate, _}}}} =
                   Socket.upgrade_tls(plain_sock, m.pair_record)

          Task.await(server, 5_000)
        end)

        assert :ok == Socket.close(plain_sock)
      end
    end

    test "respects explicit verify: :verify_none override on untrusted empty-DN server", %{
      empty_dn_tls: m
    } do
      {listen, path} = listen_unix()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          {:ok, tls_peer} = :ssl.handshake(peer, m.untrusted_server_ssl_opts, 5_000)
          :ok = :ssl.send(tls_peer, "ok")
          :ssl.close(tls_peer)
        end)

      {:ok, plain_sock} = Socket.connect({:local, path})
      {:ok, ssl_opts} = PairRecord.ssl_options(m.pair_record, verify: :verify_none)

      assert {:ok, %Socket{mode: :ssl} = tls_sock} = Socket.upgrade_tls(plain_sock, ssl_opts)
      assert {:ok, "ok"} == Socket.recv(tls_sock, 2, 5_000)
      assert :ok == Socket.close(tls_sock)
      Task.await(server, 5_000)
    end

    test "defaults reuse_sessions: false for prepared :ssl options over shared endpoints without resuming cached TLS 1.2 sessions",
         %{tls: m} do
      {listen, path} = listen_unix()
      server_tls12_opts = m.server_ssl_opts ++ [versions: [:"tlsv1.2"]]

      server =
        Task.async(fn ->
          # 1. Explicit reuse_sessions: true populates OTP's TLS 1.2 session cache for path
          {:ok, peer1} = :gen_tcp.accept(listen, 5_000)
          {:ok, tls1} = :ssl.handshake(peer1, server_tls12_opts, 5_000)
          :ok = :ssl.send(tls1, "ok")
          :ssl.close(tls1)

          # 2. Explicit reuse_sessions: true resumes the cached session (skipping verify_fun)
          {:ok, peer2} = :gen_tcp.accept(listen, 5_000)
          {:ok, tls2} = :ssl.handshake(peer2, server_tls12_opts, 5_000)
          :ok = :ssl.send(tls2, "ok")
          :ssl.close(tls2)

          # 3. Omitted :reuse_sessions (TLS 1.2) forces a fresh handshake; rejecting verify_fun fires
          {:ok, peer3} = :gen_tcp.accept(listen, 5_000)
          _ = :ssl.handshake(peer3, server_tls12_opts, 5_000)

          # 4. Omitted :reuse_sessions and :versions negotiates a fresh session
          {:ok, peer4} = :gen_tcp.accept(listen, 5_000)
          {:ok, tls4} = :ssl.handshake(peer4, server_tls12_opts, 5_000)
          :ok = :ssl.send(tls4, "ok")
          :ssl.close(tls4)

          # 5. Omitted :reuse_sessions with TLS 1.3 + 1.2 negotiates a fresh session
          {:ok, peer5} = :gen_tcp.accept(listen, 5_000)
          {:ok, tls5} = :ssl.handshake(peer5, server_tls12_opts, 5_000)
          :ok = :ssl.send(tls5, "ok")
          :ssl.close(tls5)
        end)

      raw_opts = [
        cert: m.pair_record.host_certificate,
        key: m.pair_record.host_private_key,
        cacerts: [m.pair_record.root_certificate],
        verify: :verify_peer,
        server_name_indication: :disable
      ]

      verify_counter = :counters.new(1, [])

      counting_verify_fun =
        {fn
           _cert, :valid_peer, state ->
             :counters.add(verify_counter, 1, 1)
             {:valid, state}

           _cert, {:extension, _ext}, state ->
             {:unknown, state}

           _cert, :valid, state ->
             {:valid, state}

           _cert, {:bad_cert, _reason} = event, _state ->
             {:fail, event}
         end, :ok}

      rejecting_verify_fun =
        {fn
           _cert, :valid_peer, _state -> {:fail, {:bad_cert, :rejected_by_pin}}
           _cert, {:extension, _ext}, state -> {:unknown, state}
           _cert, :valid, state -> {:valid, state}
           _cert, {:bad_cert, _reason} = event, _state -> {:fail, event}
         end, :ok}

      # 1. Explicit reuse_sessions: true caches a TLS 1.2 session for {:local, path}
      {:ok, plain1} = Socket.connect({:local, path})

      assert {:ok, %Socket{mode: :ssl, socket: raw_ssl1} = tls1} =
               Socket.upgrade_tls(
                 plain1,
                 raw_opts ++
                   [
                     versions: [:"tlsv1.2"],
                     reuse_sessions: true,
                     verify_fun: counting_verify_fun
                   ]
               )

      assert {:ok, [session_id: cached_sid]} =
               :ssl.connection_information(raw_ssl1, [:session_id])

      assert byte_size(cached_sid) > 0
      assert :counters.get(verify_counter, 1) == 1
      assert {:ok, "ok"} == Socket.recv(tls1, 2, 5_000)
      assert :ok == Socket.close(tls1)

      # 2. Explicit reuse_sessions: true resumes the cached session and skips verify_fun
      {:ok, plain2} = Socket.connect({:local, path})

      assert {:ok, %Socket{mode: :ssl, socket: raw_ssl2} = tls2} =
               Socket.upgrade_tls(
                 plain2,
                 raw_opts ++
                   [
                     versions: [:"tlsv1.2"],
                     reuse_sessions: true,
                     verify_fun: rejecting_verify_fun
                   ]
               )

      assert {:ok, [session_id: resumed_sid]} =
               :ssl.connection_information(raw_ssl2, [:session_id])

      assert resumed_sid == cached_sid
      assert {:ok, "ok"} == Socket.recv(tls2, 2, 5_000)
      assert :ok == Socket.close(tls2)

      # 3. Without :reuse_sessions, Socket.upgrade_tls/3 defaults reuse_sessions: false,
      # forcing a fresh handshake where rejecting_verify_fun rejects the peer
      capture_log(fn ->
        {:ok, plain3} = Socket.connect({:local, path})

        assert {:error, %Error{reason: :tls_failed, detail: {:tls_alert, _}}} =
                 Socket.upgrade_tls(
                   plain3,
                   raw_opts ++ [versions: [:"tlsv1.2"], verify_fun: rejecting_verify_fun]
                 )

        assert :ok == Socket.close(plain3)
      end)

      # 4. Omitting both :reuse_sessions and :versions also defaults reuse_sessions: false
      {:ok, plain4} = Socket.connect({:local, path})

      assert {:ok, %Socket{mode: :ssl, socket: raw_ssl4} = tls4} =
               Socket.upgrade_tls(plain4, raw_opts ++ [verify_fun: counting_verify_fun])

      assert {:ok, [session_id: fresh_sid4]} =
               :ssl.connection_information(raw_ssl4, [:session_id])

      assert fresh_sid4 != cached_sid
      assert :counters.get(verify_counter, 1) == 2
      assert {:ok, "ok"} == Socket.recv(tls4, 2, 5_000)
      assert :ok == Socket.close(tls4)

      # 5. Mixed TLS 1.3 + 1.2 without :reuse_sessions also defaults reuse_sessions: false
      {:ok, plain5} = Socket.connect({:local, path})

      assert {:ok, %Socket{mode: :ssl, socket: raw_ssl5} = tls5} =
               Socket.upgrade_tls(
                 plain5,
                 raw_opts ++
                   [versions: [:"tlsv1.3", :"tlsv1.2"], verify_fun: counting_verify_fun]
               )

      assert {:ok, [session_id: fresh_sid5]} =
               :ssl.connection_information(raw_ssl5, [:session_id])

      assert fresh_sid5 != cached_sid
      assert :counters.get(verify_counter, 1) == 3
      assert {:ok, "ok"} == Socket.recv(tls5, 2, 5_000)
      assert :ok == Socket.close(tls5)

      Task.await(server, 5_000)
    end

    test "prepares :reuse_sessions on raw :ssl option lists according to TLS versions and explicit overrides",
         %{tls: m} do
      {listen, path} = listen_unix()

      raw_opts = [
        cert: m.pair_record.host_certificate,
        key: m.pair_record.host_private_key,
        cacerts: [m.pair_record.root_certificate],
        verify: :verify_peer,
        server_name_indication: :disable
      ]

      cases = [
        {:default_versions, raw_opts, m.server_ssl_opts, [false]},
        {:tls12_only, raw_opts ++ [versions: [:"tlsv1.2"]],
         m.server_ssl_opts ++ [versions: [:"tlsv1.2"]], [false]},
        {:tls13_and_tls12, raw_opts ++ [versions: [:"tlsv1.3", :"tlsv1.2"]], m.server_ssl_opts,
         [false]},
        {:tls13_only, raw_opts ++ [versions: [:"tlsv1.3"]],
         m.server_ssl_opts ++ [versions: [:"tlsv1.3"]], []},
        {:duplicate_versions_last_tls13,
         raw_opts ++ [versions: [:"tlsv1.2"], versions: [:"tlsv1.3"]],
         m.server_ssl_opts ++ [versions: [:"tlsv1.3"]], []},
        {:duplicate_versions_last_tls12,
         raw_opts ++ [versions: [:"tlsv1.3"], versions: [:"tlsv1.2"]],
         m.server_ssl_opts ++ [versions: [:"tlsv1.2"]], [false]},
        {:explicit_reuse_true, raw_opts ++ [versions: [:"tlsv1.2"], reuse_sessions: true],
         m.server_ssl_opts ++ [versions: [:"tlsv1.2"]], [true]},
        {:explicit_reuse_false, raw_opts ++ [versions: [:"tlsv1.2"], reuse_sessions: false],
         m.server_ssl_opts ++ [versions: [:"tlsv1.2"]], [false]},
        {:explicit_reuse_save, raw_opts ++ [versions: [:"tlsv1.2"], reuse_sessions: :save],
         m.server_ssl_opts ++ [versions: [:"tlsv1.2"]], [:save]},
        {:proplist_atoms_tls13_only,
         [:list, active: true, packet: 4, versions: [:"tlsv1.3"]] ++ raw_opts,
         m.server_ssl_opts ++ [versions: [:"tlsv1.3"]], []},
        {:proplist_atoms_tls12_only,
         [:list, active: true, packet: 4, versions: [:"tlsv1.2"]] ++ raw_opts,
         m.server_ssl_opts ++ [versions: [:"tlsv1.2"]], [false]}
      ]

      server =
        Task.async(fn ->
          for {_label, _client_opts, server_opts, _expected} <- cases do
            {:ok, peer} = :gen_tcp.accept(listen, 5_000)
            {:ok, tls_peer} = :ssl.handshake(peer, server_opts, 5_000)
            :ok = :ssl.send(tls_peer, "ok")
            :ssl.close(tls_peer)
          end

          {:ok, malformed_peer} = :gen_tcp.accept(listen, 5_000)
          receive do: (:close_malformed -> :gen_tcp.close(malformed_peer))
        end)

      for {label, client_opts, _server_opts, expected_reuse_values} <- cases do
        {:ok, plain_sock} = Socket.connect({:local, path})

        {result, ssl_connect_opts} =
          trace_ssl_connect_opts(fn -> Socket.upgrade_tls(plain_sock, client_opts) end)

        assert {:ok, %Socket{mode: :ssl, socket: raw_ssl} = tls_sock} = result,
               "expected #{label} upgrade to succeed, got: #{inspect(result)}"

        assert ssl_opt_values(ssl_connect_opts, :reuse_sessions) == expected_reuse_values,
               "unexpected :reuse_sessions for #{label}: #{inspect(ssl_connect_opts)}"

        assert {:ok, sock_opts} = :ssl.getopts(raw_ssl, [:mode, :active, :packet])
        assert_raw_passive_binary(sock_opts)
        assert {:ok, "ok"} == Socket.recv(tls_sock, 2, 5_000)
        assert :ok == Socket.close(tls_sock)
      end

      # Improper list in :versions raises ArgumentError without leaking option values
      {:ok, malformed_sock} = Socket.connect({:local, path})

      err =
        assert_raise ArgumentError, fn ->
          Socket.upgrade_tls(malformed_sock,
            verify: :verify_none,
            versions: [:"tlsv1.3" | :bad_tail]
          )
        end

      assert Exception.message(err) == "invalid :ssl options"
      assert :ok == Socket.close(malformed_sock)

      send(server.pid, :close_malformed)
      Task.await(server, 5_000)
    end
  end

  describe "TLS upgrade timeout budget" do
    test "deducts credential preparation and socket setup time from :ssl.connect/3 timeout", %{
      tls: m
    } do
      {listen, path} = listen_unix()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          {:ok, tls_peer} = :ssl.handshake(peer, m.server_ssl_opts, 5_000)
          :ssl.close(tls_peer)
        end)

      {:ok, plain_sock} = Socket.connect({:local, path})

      # 1. Start at 1_000_000 us with 5_000 ms budget -> deadline 6_000_000 us.
      # 2. After prepare_ssl_options: 2_200_000 us (3_800 ms remaining).
      # 3. After ensure_raw_passive_binary / enforce_raw_passive_binary:
      #    3_000_000 us (3_000 ms remaining).
      {result, calls} =
        trace_tls_upgrade([1_000_000, 2_200_000, 3_000_000], fn ->
          Socket.upgrade_tls(plain_sock, m.pair_record_map, 5_000)
        end)

      assert {:ok, %Socket{mode: :ssl} = tls_sock} = result
      assert_setup_then_connect(calls, 3_000)

      assert :ok == Socket.close(tls_sock)
      Task.await(server, 5_000)
    end

    test "skips :inet.setopts/2 and :ssl.connect/3 when credential preparation exhausts the budget",
         %{tls: m} do
      {listen, path} = listen_unix()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          receive do: (:close -> :gen_tcp.close(peer))
        end)

      {:ok, plain_sock} = Socket.connect({:local, path})
      assert :ok == Socket.setopts(plain_sock, active: :once)

      # Exact exhaustion (elapsed == timeout).
      {result, calls} =
        trace_tls_upgrade([1_000_000, 1_500_000], fn ->
          Socket.upgrade_tls(plain_sock, m.pair_record_map, 500)
        end)

      assert {:error, %Error{reason: :tls_failed, detail: :timeout}} = result
      assert [] = calls

      # Socket remains open and unmutated on fail-fast timeout.
      assert {:ok, opts} = :inet.getopts(plain_sock.socket, [:active])
      assert Keyword.fetch!(opts, :active) == :once
      assert :ok == Socket.close(plain_sock)

      send(server.pid, :close)
      Task.await(server, 5_000)
    end

    test "skips :ssl.connect/3 when socket setup exhausts the remaining budget", %{tls: m} do
      {listen, path} = listen_unix()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          receive do: (:close -> :gen_tcp.close(peer))
        end)

      {:ok, plain_sock} = Socket.connect({:local, path})

      # Credential preparation leaves 100 ms; socket setup runs 100 ms past the deadline.
      {result, calls} =
        trace_tls_upgrade([1_000_000, 1_400_000, 1_600_000], fn ->
          Socket.upgrade_tls(plain_sock, m.pair_record_map, 500)
        end)

      assert {:error, %Error{reason: :tls_failed, detail: :timeout}} = result
      assert [{:inet_setopts, _}] = calls

      # Socket remains open for caller cleanup.
      assert :ok == Socket.close(plain_sock)

      send(server.pid, :close)
      Task.await(server, 5_000)
    end

    test "fails fast on zero timeout without mutating socket or handshaking, while still validating options",
         %{tls: m} do
      {listen, path} = listen_unix()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          receive do: (:close -> :gen_tcp.close(peer))
        end)

      {:ok, plain_sock} = Socket.connect({:local, path})
      assert :ok == Socket.setopts(plain_sock, active: :once)

      assert_raise ArgumentError, ~r/paused TLS handshakes/, fn ->
        Socket.upgrade_tls(plain_sock, [{:handshake, :hello}], 0)
      end

      {result, calls} =
        trace_tls_upgrade([1_000_000, 1_000_000], fn ->
          Socket.upgrade_tls(plain_sock, m.pair_record, 0)
        end)

      assert {:error, %Error{reason: :tls_failed, detail: :timeout}} = result
      assert [] = calls

      assert {:ok, opts} = :inet.getopts(plain_sock.socket, [:active])
      assert Keyword.fetch!(opts, :active) == :once
      assert :ok == Socket.close(plain_sock)

      send(server.pid, :close)
      Task.await(server, 5_000)
    end

    test "passes :infinity straight to :ssl.connect/3 without reading the clock", %{tls: m} do
      {listen, path} = listen_unix()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          {:ok, tls_peer} = :ssl.handshake(peer, m.server_ssl_opts, 5_000)
          :ssl.close(tls_peer)
        end)

      {:ok, plain_sock} = Socket.connect({:local, path})

      {result, calls} =
        trace_tls_upgrade(
          fn -> raise "clock should not be read for :infinity timeout" end,
          fn -> Socket.upgrade_tls(plain_sock, m.pair_record, :infinity) end
        )

      assert {:ok, %Socket{mode: :ssl} = tls_sock} = result
      assert_setup_then_connect(calls, :infinity)

      assert :ok == Socket.close(tls_sock)
      Task.await(server, 5_000)
    end

    test "rounds positive sub-millisecond remainders up to 1 ms before :ssl.connect/3", %{tls: m} do
      {listen, path} = listen_unix()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          receive do: (:close -> :gen_tcp.close(peer))
        end)

      {:ok, plain_sock} = Socket.connect({:local, path})

      # 1 ms budget = 1_000 us; 1_000_000 + 1_000 - 1_000_999 = 1 us remaining -> rounds up to 1 ms.
      # The server stays silent so the assertion depends only on the traced timeout value.
      {result, calls} =
        trace_tls_upgrade([1_000_000, 1_000_500, 1_000_999], fn ->
          Socket.upgrade_tls(plain_sock, m.pair_record, 1)
        end)

      assert {:error, %Error{reason: :tls_failed, detail: :timeout}} = result
      assert_setup_then_connect(calls, 1)

      assert :ok == Socket.close(plain_sock)
      send(server.pid, :close)
      Task.await(server, 5_000)
    end
  end

  defp assert_setup_then_connect(calls, expected_timeout) do
    assert [{:inet_setopts, _}, {:ssl_connect, ^expected_timeout} | rest] = calls
    refute Enum.any?(rest, &match?({:ssl_connect, _}, &1))
  end

  defp trace_tls_upgrade(clock_spec, fun) do
    test_pid = self()
    clock_fun = build_clock_fun(clock_spec)

    collector =
      Task.async(fn ->
        collect_tls_upgrade_traces(test_pid, [])
      end)

    trace = :trace.session_create(:tls_upgrade_budget, collector.pid, [])

    try do
      :trace.function(trace, {:inet, :setopts, 2}, true, [])
      :trace.function(trace, {:ssl, :connect, 3}, true, [])
      :trace.process(trace, test_pid, true, [:call])
      Socket.put_clock(clock_fun)

      result =
        try do
          fun.()
        after
          Socket.clear_clock()
          Process.delete({__MODULE__, :clock_timestamps})
          :trace.process(trace, test_pid, false, [:call])
        end

      ref = :trace.delivered(trace, test_pid)
      receive do: ({:trace_delivered, ^test_pid, ^ref} -> :ok)
      :trace.session_destroy(trace)
      send(collector.pid, :stop)
      {result, Task.await(collector, 5_000)}
    catch
      kind, reason ->
        :trace.session_destroy(trace)
        send(collector.pid, :stop)
        _ = Task.await(collector, 5_000)
        :erlang.raise(kind, reason, __STACKTRACE__)
    end
  end

  defp build_clock_fun(fun) when is_function(fun, 0), do: fun

  defp build_clock_fun(timestamps) when is_list(timestamps) do
    key = {__MODULE__, :clock_timestamps}
    Process.put(key, timestamps)

    fn ->
      case Process.get(key) do
        [next | rest] ->
          Process.put(key, rest)
          next

        [] ->
          raise "clock read more times than expected"
      end
    end
  end

  defp collect_tls_upgrade_traces(test_pid, acc) do
    receive do
      {:trace, ^test_pid, :call, {:inet, :setopts, [_sock, opts]}} ->
        collect_tls_upgrade_traces(test_pid, [{:inet_setopts, opts} | acc])

      {:trace, ^test_pid, :call, {:ssl, :connect, [_sock, _opts, timeout]}} ->
        collect_tls_upgrade_traces(test_pid, [{:ssl_connect, timeout} | acc])

      :stop ->
        Enum.reverse(acc)
    end
  end

  defp trace_ssl_connect_opts(fun) do
    test_pid = self()

    collector =
      Task.async(fn ->
        collect_ssl_connect_opts(test_pid, nil)
      end)

    trace = :trace.session_create(:tls_upgrade_ssl_opts, collector.pid, [])

    try do
      :trace.function(trace, {:ssl, :connect, 3}, true, [])
      :trace.process(trace, test_pid, true, [:call])

      result =
        try do
          fun.()
        after
          :trace.process(trace, test_pid, false, [:call])
        end

      ref = :trace.delivered(trace, test_pid)
      receive do: ({:trace_delivered, ^test_pid, ^ref} -> :ok)
      :trace.session_destroy(trace)
      send(collector.pid, :stop)
      {result, Task.await(collector, 5_000)}
    catch
      kind, reason ->
        :trace.session_destroy(trace)
        send(collector.pid, :stop)
        _ = Task.await(collector, 5_000)
        :erlang.raise(kind, reason, __STACKTRACE__)
    end
  end

  defp collect_ssl_connect_opts(test_pid, captured) do
    receive do
      {:trace, ^test_pid, :call, {:ssl, :connect, [_sock, opts, _timeout]}} ->
        collect_ssl_connect_opts(test_pid, opts)

      :stop ->
        captured
    end
  end

  defp ssl_opt_values(opts, key) do
    for {^key, value} <- opts, do: value
  end

  describe "Cordial.Lockdown over a real socket + TLS upgrade" do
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
          accept_mux_connect(peer)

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

      {:ok, conn} = Lockdown.connect(%Device{id: 1}, endpoint: {:local, path})
      assert {:ok, "com.apple.mobile.lockdown"} == Lockdown.query_type(conn)
      assert {:ok, session} = Lockdown.start_session(conn, pair_record: m.pair_record_map)

      assert {:ok, %{port: 54_321, ssl?: false}} ==
               Lockdown.start_service(session, "com.apple.syslog_relay")

      assert :ok == Lockdown.stop_session(session)
      Task.await(server, 5_000)
    end

    test "preserves the underlying SSL error without double-wrapping when the TLS upgrade fails",
         %{tls: m} do
      {listen, path} = listen_unix()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          accept_mux_connect(peer)
          {:ok, <<len::unsigned-big-32>>} = :gen_tcp.recv(peer, 4, 5_000)
          {:ok, _payload} = :gen_tcp.recv(peer, len, 5_000)

          {:ok, bin} =
            LengthFrame.encode_plist(%{"SessionID" => "sess-fail", "EnableSessionSSL" => true})

          :ok = :gen_tcp.send(peer, bin)
          _ = :ssl.handshake(peer, m.untrusted_server_ssl_opts, 5_000)
        end)

      {:ok, conn} = Lockdown.connect(%Device{id: 1}, endpoint: {:local, path})

      capture_log(fn ->
        assert {:error, %Error{reason: :tls_failed, detail: detail}} =
                 Lockdown.start_session(conn, pair_record: m.pair_record_map)

        refute match?(%Error{}, detail)
        assert match?({:tls_alert, {:unknown_ca, _}}, detail)
        Task.await(server, 5_000)
      end)

      assert {:error, %Error{reason: :closed}} = Lockdown.query_type(conn)
    end

    test "bounds a stalled StartSession TLS handshake by the request timeout and closes the socket",
         %{tls: m} do
      {listen, port} = listen_tcp()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          accept_mux_connect(peer)
          {:ok, <<len::unsigned-big-32>>} = :gen_tcp.recv(peer, 4, 5_000)
          {:ok, payload} = :gen_tcp.recv(peer, len, 5_000)
          {:ok, %{"Request" => "StartSession"}} = LengthFrame.decode_raw_plist(payload)

          {:ok, reply} =
            LengthFrame.encode_plist(%{"SessionID" => "stalled-sess", "EnableSessionSSL" => true})

          :ok = :gen_tcp.send(peer, reply)

          # Remain silent during the TLS handshake and verify the client closes the TCP socket.
          wait_tcp_closed(peer, System.monotonic_time(:millisecond) + 5_000)
        end)

      {:ok, conn} = Lockdown.connect(%Device{id: 1}, endpoint: {:tcp, "127.0.0.1", port})
      started_ms = System.monotonic_time(:millisecond)

      assert {:error, %Error{reason: :timeout}} =
               Lockdown.start_session(conn, pair_record: m.pair_record_map, timeout: 400)

      assert System.monotonic_time(:millisecond) - started_ms < 2_000
      assert {:closed, true} == Task.await(server, 5_000)
      assert {:error, %Error{reason: :closed}} = Lockdown.query_type(conn)
    end
  end

  # Answers the usbmuxd Connect request that precedes the lockdownd stream.
  defp accept_mux_connect(peer) do
    {:ok, <<size::unsigned-little-32>> = prefix} = :gen_tcp.recv(peer, 4, 5_000)
    {:ok, rest} = :gen_tcp.recv(peer, size - 4, 5_000)

    {:ok, %{tag: tag, payload: %{"MessageType" => "Connect"}}} =
      MuxFrame.decode_plist(prefix <> rest)

    {:ok, reply} = MuxFrame.encode_plist(tag, %{"MessageType" => "Result", "Number" => 0})
    :ok = :gen_tcp.send(peer, reply)
  end

  defp wait_tcp_closed(peer, deadline_ms, saw_bytes? \\ false) do
    remaining = max(deadline_ms - System.monotonic_time(:millisecond), 0)

    case :gen_tcp.recv(peer, 0, remaining) do
      {:ok, bytes} -> wait_tcp_closed(peer, deadline_ms, saw_bytes? or byte_size(bytes) > 0)
      {:error, :closed} -> {:closed, saw_bytes?}
      {:error, reason} -> {:error, reason}
    end
  end

  describe "validation and error handling" do
    test "returns runtime errors for unreachable endpoints and raises for malformed ones" do
      assert {:local, "/var/run/usbmuxd"} == Socket.default_endpoint()

      assert {:error, %Error{reason: :transport_error, detail: :enoent}} =
               Socket.connect({:local, Sync.temp_socket_path("cordial_missing")})

      for endpoint <- [
            {:local, ""},
            {:local, "/tmp/" <> String.duplicate("a", 200)},
            {:tcp, "127.0.0.1", 0},
            {:tcp, <<0xFF, 0xFE>>, 80},
            {:tcp, [?a | :bad], 80},
            :bad
          ] do
        assert_raise ArgumentError, ~r/invalid endpoint/, fn -> Socket.connect(endpoint) end
      end

      assert_raise ArgumentError, ~r/invalid timeout/, fn ->
        Socket.connect({:local, "/x"}, -1)
      end

      assert_raise ArgumentError, ~r/invalid timeout/, fn ->
        Socket.connect({:local, "/x"}, timeout: 1_000)
      end
    end

    test "send/3 bounds backpressured iolist sends, closes on timeout, restores options, and validates arguments" do
      {listen, port} = listen_tcp(recbuf: 4_096)

      server =
        Task.async(fn ->
          {:ok, peer1} = :gen_tcp.accept(listen, 5_000)
          {:ok, "hello"} = :gen_tcp.recv(peer1, 5, 5_000)
          :gen_tcp.close(peer1)

          {:ok, peer2} = :gen_tcp.accept(listen, 5_000)
          receive do: (:close_peer2 -> :ok)
          :gen_tcp.close(peer2)
        end)

      # 1. Normal send/3 validates arguments and restores prior send_timeout options
      {:ok, sock1} = Socket.connect({:tcp, "127.0.0.1", port})
      assert :ok == Socket.setopts(sock1, send_timeout: 2_345, send_timeout_close: true)

      assert_raise FunctionClauseError, fn -> Socket.send(sock1, "hello", -1) end
      assert_raise FunctionClauseError, fn -> Socket.send(sock1, 123, 50) end
      assert_raise ArgumentError, fn -> Socket.send(sock1, [1_000], 50) end

      assert :ok == Socket.send(sock1, ["hel", "lo"], 500)

      assert {:ok, restored} = :inet.getopts(sock1.socket, [:send_timeout, :send_timeout_close])
      assert Keyword.fetch!(restored, :send_timeout) == 2_345
      assert Keyword.fetch!(restored, :send_timeout_close) == true

      assert :ok == Socket.close(sock1)
      assert {:error, %Error{reason: :closed}} = Socket.send(sock1, "after-close", 50)

      # 2. Backpressured large iolist send times out and closes the socket
      {:ok, sock2} = Socket.connect({:tcp, "127.0.0.1", port})
      assert :ok == Socket.setopts(sock2, sndbuf: 4_096)
      big_iolist = [:binary.copy("a", 1_000_000), :binary.copy("b", 1_000_000)]

      started_ms = System.monotonic_time(:millisecond)
      assert {:error, %Error{reason: :timeout}} = Socket.send(sock2, big_iolist, 50)
      assert System.monotonic_time(:millisecond) - started_ms < 2_000

      assert {:error, %Error{reason: :closed}} = Socket.send(sock2, "x", 50)
      assert {:error, %Error{reason: :closed}} = Socket.recv(sock2, 1, 50)

      send(server.pid, :close_peer2)
      Task.await(server, 5_000)
    end

    test "send/2 honors a configured :send_timeout" do
      {listen, port} = listen_tcp(recbuf: 4_096)

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          receive do: (:close_peer -> :ok)
          :gen_tcp.close(peer)
        end)

      {:ok, sock} = Socket.connect({:tcp, "127.0.0.1", port})

      assert :ok ==
               Socket.setopts(sock, sndbuf: 4_096, send_timeout: 50, send_timeout_close: true)

      # The first write is queued in the port; the second blocks behind it.
      assert :ok == Socket.send(sock, :binary.copy("a", 2_000_000))

      started_ms = System.monotonic_time(:millisecond)
      assert {:error, %Error{reason: :timeout}} = Socket.send(sock, :binary.copy("b", 200_000))
      assert System.monotonic_time(:millisecond) - started_ms < 2_000

      send(server.pid, :close_peer)
      Task.await(server, 5_000)
    end

    test "send/3 aborts promptly without waiting to drain queued bytes when a deadline expires mid-send" do
      {listen, port} = listen_tcp(recbuf: 4_096)

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          receive do: (:close_peer -> :ok)
          :gen_tcp.close(peer)
        end)

      {:ok, sock} = Socket.connect({:tcp, "127.0.0.1", port})
      assert :ok == Socket.setopts(sock, sndbuf: 4_096)

      # Fill the TCP buffers so the port queue retains unsent bytes before the
      # timed send runs, guaranteeing the write enters the busy/abort path.
      assert :ok == Socket.send(sock, :binary.copy("p", 2_000_000))
      assert {:queue_size, q} = :erlang.port_info(sock.socket, :queue_size)
      assert q > 0

      started_ms = System.monotonic_time(:millisecond)

      assert {:error, %Error{reason: :timeout}} =
               Socket.send(sock, :binary.copy("q", 200_000), 25)

      elapsed_ms = System.monotonic_time(:millisecond) - started_ms

      # Ordinary :gen_tcp.close/1 stalls ~5_000ms trying to flush queued bytes.
      assert elapsed_ms < 2_000
      assert {:error, %Error{reason: :closed}} = Socket.send(sock, "x", 50)
      assert {:error, %Error{reason: :closed}} = Socket.recv(sock, 1, 50)

      send(server.pid, :close_peer)
      Task.await(server, 5_000)
    end

    test "send/3 supports OTP's :socket backend handles" do
      {:ok, listen} =
        :gen_tcp.listen(0, [
          {:inet_backend, :socket},
          :binary,
          {:ip, {127, 0, 0, 1}},
          {:active, false},
          {:packet, :raw}
        ])

      {:ok, port} = :inet.port(listen)
      on_exit(fn -> :gen_tcp.close(listen) end)

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          {:ok, "ab"} = :gen_tcp.recv(peer, 2, 5_000)
          :gen_tcp.close(peer)
        end)

      {:ok, raw_sock} =
        :gen_tcp.connect({127, 0, 0, 1}, port, [
          {:inet_backend, :socket},
          :binary,
          {:active, false},
          {:packet, :raw}
        ])

      sock = %Socket{mode: :tcp, socket: raw_sock}
      assert :ok == Socket.send(sock, "a", 500)
      assert :ok == Socket.send(sock, "b", :infinity)
      assert :ok == Socket.close(sock)
      assert {:error, %Error{reason: :closed}} = Socket.send(sock, "c", 50)

      Task.await(server, 5_000)
    end
  end
end
