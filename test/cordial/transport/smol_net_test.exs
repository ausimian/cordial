defmodule Cordial.Transport.SmolNetTest do
  use ExUnit.Case, async: true

  @compile {:no_warn_undefined, [SmolNet, SmolNet.Inet.Tcp, SmolNet.Inet6.Tcp, SmolNet.Loopback]}

  alias Cordial.Error
  alias Cordial.Transport.SmolNet, as: SmolNetTransport

  @ipv4 {127, 0, 0, 1}
  @ipv6 {0, 0, 0, 0, 0, 0, 0, 1}

  if SmolNetTransport.available?() do
    import ExUnit.CaptureLog

    alias Cordial.Channel
    alias Cordial.Transport.PairRecord

    setup_all do
      {:ok, tls: tls_materials(), empty_dn_tls: empty_dn_tls_materials()}
    end

    defp start_loopback_stack(opts \\ []) do
      defaults = [
        addresses: [{@ipv4, 8}, {@ipv6, 128}],
        mtu: 4_096
      ]

      {:ok, link, stack} = SmolNet.Loopback.start_link(Keyword.merge(defaults, opts))

      on_exit(fn ->
        _ = SmolNet.stop_stack(stack)
        Process.exit(link, :normal)
      end)

      stack
    end

    defp listen_smolnet(stack, :inet, extra_opts) do
      {:ok, listener} =
        :gen_tcp.listen(
          0,
          [
            {:tcp_module, SmolNet.Inet.Tcp},
            {:smolnet_stack, stack},
            :inet,
            {:ip, @ipv4},
            :binary,
            active: false,
            packet: :raw
          ] ++ extra_opts
        )

      {:ok, port} = :inet.port(listener)
      on_exit(fn -> :gen_tcp.close(listener) end)
      {listener, @ipv4, port}
    end

    defp listen_smolnet(stack, :inet6, extra_opts) do
      {:ok, listener} =
        :gen_tcp.listen(
          0,
          [
            {:tcp_module, SmolNet.Inet6.Tcp},
            {:smolnet_stack, stack},
            :inet6,
            {:ip, @ipv6},
            :binary,
            active: false,
            packet: :raw
          ] ++ extra_opts
        )

      {:ok, port} = :inet.port(listener)
      on_exit(fn -> :gen_tcp.close(listener) end)
      {listener, @ipv6, port}
    end

    defp smolnet_cb_info(:inet), do: {SmolNet.Inet.Tcp, :tcp, :tcp_closed, :tcp_error}
    defp smolnet_cb_info(:inet6), do: {SmolNet.Inet6.Tcp, :tcp, :tcp_closed, :tcp_error}

    defp assert_raw_passive_binary(opts) do
      assert Keyword.fetch!(opts, :mode) == :binary
      assert Keyword.fetch!(opts, :active) == false
      assert Keyword.fetch!(opts, :packet) in [:raw, 0]
    end

    defp tls_materials do
      key_opts = [key: {:namedCurve, :secp256r1}, digest: :sha256]
      root = :public_key.pkix_test_root_cert("Cordial SmolNet Root", key_opts)
      other_root = :public_key.pkix_test_root_cert("SmolNet Untrusted Root", key_opts)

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
          Pealist.Data.new(
            :public_key.pem_encode([{:Certificate, host_cert_der, :not_encrypted}])
          ),
        "HostPrivateKey" =>
          Pealist.Data.new(:public_key.pem_encode([{key_type, key_der, :not_encrypted}])),
        "RootCertificate" =>
          Pealist.Data.new(
            :public_key.pem_encode([{:Certificate, root_cert_der, :not_encrypted}])
          ),
        "HostID" => "SMOLNET-HOST-UUID",
        "SystemBUID" => "SMOLNET-BUID-UUID"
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
      untrusted_cert_der = sign_cert.(0, other_key, other_key, false, empty_dn)

      host_key_der = :public_key.der_encode(:ECPrivateKey, host_key)
      device_key_der = :public_key.der_encode(:ECPrivateKey, device_key)
      other_key_der = :public_key.der_encode(:ECPrivateKey, other_key)

      pair_record_map = %{
        "HostCertificate" =>
          Pealist.Data.new(
            :public_key.pem_encode([{:Certificate, host_cert_der, :not_encrypted}])
          ),
        "HostPrivateKey" =>
          Pealist.Data.new(
            :public_key.pem_encode([{:ECPrivateKey, host_key_der, :not_encrypted}])
          ),
        "RootCertificate" =>
          Pealist.Data.new(
            :public_key.pem_encode([{:Certificate, root_cert_der, :not_encrypted}])
          ),
        "DeviceCertificate" =>
          Pealist.Data.new(
            :public_key.pem_encode([{:Certificate, device_cert_der, :not_encrypted}])
          ),
        "HostID" => "HOST-UUID-SMOL-APPLE",
        "SystemBUID" => "BUID-UUID-SMOL-APPLE"
      }

      {:ok, pair_record} = PairRecord.from_map(pair_record_map)

      server_opts = fn cert, key ->
        [cert: cert, key: {:ECPrivateKey, key}, active: false, packet: :raw, mode: :binary]
      end

      %{
        pair_record_map: pair_record_map,
        pair_record: pair_record,
        device_server_ssl_opts: server_opts.(device_cert_der, device_key_der),
        untrusted_server_ssl_opts: server_opts.(untrusted_cert_der, other_key_der)
      }
    end

    describe "availability and endpoint validation" do
      test "reports available? true when :smolnet is loaded and rejects invalid endpoints/timeouts" do
        assert SmolNetTransport.available?()
        stack = start_loopback_stack()

        for bad_endpoint <- [
              {:local, "/var/run/usbmuxd"},
              {:tcp, "127.0.0.1", 80},
              {:smolnet, stack, "127.0.0.1", 80},
              {:smolnet, stack, @ipv4, 0},
              {:smolnet, stack, @ipv4, 65_536},
              {:smolnet, :not_a_stack, @ipv4, 80},
              {:smolnet, stack, {999, 0, 0, 1}, 80}
            ] do
          assert_raise ArgumentError, fn -> SmolNetTransport.connect(bad_endpoint, 1_000) end
        end

        assert_raise ArgumentError, fn ->
          SmolNetTransport.connect({:smolnet, stack, @ipv6, 80}, -1)
        end

        timeout_err =
          assert_raise ArgumentError, fn ->
            SmolNetTransport.connect({:smolnet, stack, @ipv6, 80}, :"secret-timeout-value")
          end

        assert Exception.message(timeout_err) == "invalid timeout"
        refute Exception.message(timeout_err) =~ "secret-timeout-value"
      end
    end

    describe "passive exact reads, idle probe, and IPv4/IPv6 connections" do
      for family <- [:inet, :inet6] do
        test "connects over #{family} in raw passive binary mode with exact reads and mid-read EOF close" do
          stack = start_loopback_stack()
          {listener, ip, port} = listen_smolnet(stack, unquote(family), [])
          parent = self()

          server =
            Task.async(fn ->
              {:ok, peer} = :gen_tcp.accept(listener, 5_000)
              {:ok, "ping!"} = :gen_tcp.recv(peer, 5, 5_000)
              :ok = :gen_tcp.send(peer, "po")
              Process.sleep(10)
              :ok = :gen_tcp.send(peer, "ng12")
              receive do: (:send_buffered -> :ok)
              :ok = :gen_tcp.send(peer, "buf")
              send(parent, :buffered_sent)
              {:ok, "more"} = :gen_tcp.recv(peer, 4, 5_000)
              # Send fewer bytes than the client asks for, then close
              :ok = :gen_tcp.send(peer, "ab")
              :gen_tcp.close(peer)
            end)

          assert {:ok, %SmolNetTransport{mode: :tcp, family: unquote(family), socket: raw} = sock} =
                   SmolNetTransport.connect({:smolnet, stack, ip, port}, 5_000)

          refute SmolNetTransport.tls?(sock)

          assert {:ok, opts} = :inet.getopts(raw, [:mode, :active, :packet, :nodelay])
          assert_raw_passive_binary(opts)
          assert Keyword.fetch!(opts, :nodelay) == true

          # Idle probe (length 0, timeout 0) returns :timeout immediately when no bytes await
          assert {:error, %Error{reason: :timeout}} = SmolNetTransport.recv(sock, 0, 0)
          assert {:error, %Error{reason: :timeout}} = SmolNetTransport.recv(sock, 0, 20)

          # send accepts iodata; exact read waits across split chunks
          assert :ok == SmolNetTransport.send(sock, ["pi", ?n, "g!"])
          assert {:ok, "pong"} == SmolNetTransport.recv(sock, 4, 5_000)
          assert {:ok, "12"} == SmolNetTransport.recv(sock, 0, 5_000)

          # Idle probe returns waiting bytes when present
          send(server.pid, :send_buffered)
          assert_receive :buffered_sent, 5_000
          # Allow loopback delivery to reach socket buffer
          assert {:ok, "buf"} == poll_idle_probe(sock, 50)

          # Exact read MUST return :closed (never truncated "ab") when peer closes mid-read
          assert :ok == SmolNetTransport.send(sock, "more")
          assert {:error, %Error{reason: :closed}} = SmolNetTransport.recv(sock, 5, 5_000)

          # Idle probe on closed peer returns :closed
          assert {:error, %Error{reason: :closed}} = SmolNetTransport.recv(sock, 0, 0)

          assert :ok == SmolNetTransport.close(sock)
          assert :ok == SmolNetTransport.close(sock)
          Task.await(server, 5_000)
        end
      end
    end

    defp poll_idle_probe(sock, attempts) when attempts > 0 do
      case SmolNetTransport.recv(sock, 0, 0) do
        {:error, %Error{reason: :timeout}} ->
          Process.sleep(5)
          poll_idle_probe(sock, attempts - 1)

        other ->
          other
      end
    end

    describe "ownership transfer, setopts, and active message delivery" do
      test "supports controlling_process, active :once/true, handle_msg, and explicit option errors" do
        stack = start_loopback_stack()
        {listener, ip, port} = listen_smolnet(stack, :inet6, [])
        parent = self()

        server =
          Task.async(fn ->
            {:ok, peer} = :gen_tcp.accept(listener, 5_000)
            :ok = :gen_tcp.send(peer, "first")
            receive do: (:send_second -> :ok)
            :ok = :gen_tcp.send(peer, "second")
            :gen_tcp.close(peer)
          end)

        {:ok, sock} = SmolNetTransport.connect({:smolnet, stack, ip, port}, 5_000)

        # Framing-breaking options raise ArgumentError without echoing option values
        for opts <- [
              [:list],
              [mode: :list],
              [packet: 4],
              [active: 2],
              [header: 2],
              [deliver: :port]
            ] do
          assert_raise ArgumentError, fn -> SmolNetTransport.setopts(sock, opts) end
        end

        secret_opt_err =
          assert_raise ArgumentError, fn ->
            SmolNetTransport.setopts(sock, deliver: :"secret-deliver-value")
          end

        refute Exception.message(secret_opt_err) =~ "secret-deliver-value"

        bad_shape_err =
          assert_raise ArgumentError, fn ->
            SmolNetTransport.setopts(sock, ["secret-raw-option"])
          end

        refute Exception.message(bad_shape_err) =~ "secret-raw-option"

        # Valid raw binary framing no-ops succeed
        assert :ok == SmolNetTransport.setopts(sock, header: 0, deliver: :term)
        assert :ok == SmolNetTransport.setopts(sock, [])

        # Runtime options unsupported by SmolNet return explicit structured errors
        for unsupported <- [[recbuf: 4_096], [sndbuf: 4_096], [linger: {true, 0}]] do
          assert {:error, %Error{reason: :transport_error, detail: :einval}} =
                   SmolNetTransport.setopts(sock, unsupported)
        end

        assert :ok == SmolNetTransport.setopts(sock, active: :once)

        assert_receive msg, 5_000
        assert {:data, "first"} == SmolNetTransport.handle_msg(msg, sock)
        assert :ignore == SmolNetTransport.handle_msg({:tcp, make_ref(), "other"}, sock)
        assert :ignore == SmolNetTransport.handle_msg({:ssl, sock.socket, "wrong-mode"}, sock)

        assert {:error, %Error{reason: :transport_error, detail: :econnreset}} ==
                 SmolNetTransport.handle_msg({:tcp_error, sock.socket, :econnreset}, sock)

        receiver =
          spawn_link(fn ->
            receive do
              {:take, handed_sock} ->
                :ok = SmolNetTransport.setopts(handed_sock, active: true)
                send(parent, :armed)

                receive do
                  m1 -> send(parent, {:ev1, SmolNetTransport.handle_msg(m1, handed_sock)})
                end

                receive do
                  m2 -> send(parent, {:ev2, SmolNetTransport.handle_msg(m2, handed_sock)})
                end
            end
          end)

        assert :ok == SmolNetTransport.controlling_process(sock, receiver)
        send(receiver, {:take, sock})
        assert_receive :armed, 5_000

        send(server.pid, :send_second)
        assert_receive {:ev1, {:data, "second"}}, 5_000
        assert_receive {:ev2, :closed}, 5_000

        assert :ok == SmolNetTransport.close(sock)
        assert {:error, %Error{reason: :closed}} = SmolNetTransport.setopts(sock, [])
        assert {:error, %Error{reason: :closed}} = SmolNetTransport.setopts(sock, deliver: :term)
        Task.await(server, 5_000)
      end
    end

    describe "finite writes" do
      test "chunks large payloads under a finite deadline and restores prior send options" do
        stack = start_loopback_stack()
        {listener, ip, port} = listen_smolnet(stack, :inet6, [])
        payload = :crypto.strong_rand_bytes(150_000)

        server =
          Task.async(fn ->
            {:ok, peer} = :gen_tcp.accept(listener, 5_000)
            {:ok, received} = :gen_tcp.recv(peer, byte_size(payload), 5_000)
            :gen_tcp.close(peer)
            received
          end)

        {:ok, sock} = SmolNetTransport.connect({:smolnet, stack, ip, port}, 5_000)

        assert :ok ==
                 SmolNetTransport.setopts(sock, send_timeout: 12_345, send_timeout_close: false)

        assert :ok == SmolNetTransport.send(sock, payload, 5_000)

        assert {:ok, restored} = :inet.getopts(sock.socket, [:send_timeout, :send_timeout_close])
        assert Keyword.fetch!(restored, :send_timeout) == 12_345
        assert Keyword.fetch!(restored, :send_timeout_close) == false

        assert Task.await(server, 5_000) == payload
        assert :ok == SmolNetTransport.close(sock)
      end

      test "times out against a stalled reader, normalizes partial write timeouts, and closes socket" do
        stack = start_loopback_stack()
        {listener, ip, port} = listen_smolnet(stack, :inet6, recbuf: 1_024)
        parent = self()

        server =
          Task.async(fn ->
            {:ok, peer} = :gen_tcp.accept(listener, 5_000)
            send(parent, :accepted)
            receive do: (:done -> :gen_tcp.close(peer))
          end)

        {:ok, sock} = SmolNetTransport.connect({:smolnet, stack, ip, port}, 5_000)
        assert_receive :accepted, 5_000

        # Exceed the combined native sndbuf (256 KiB) + peer recbuf (1 KiB) so send blocks and times out.
        huge = :binary.copy(<<0xAA>>, 400_000)
        assert {:error, %Error{reason: :timeout}} = SmolNetTransport.send(sock, huge, 40)

        # Socket must be closed after finite-write timeout so later operations fail with :closed.
        assert {:error, %Error{reason: :closed}} = SmolNetTransport.send(sock, "after", 100)
        assert {:error, %Error{reason: :closed}} = SmolNetTransport.recv(sock, 1, 100)

        send(server.pid, :done)
        Task.await(server, 5_000)
      end

      test "aborts and closes when finite deadline expires between chunks" do
        stack = start_loopback_stack()
        {listener, ip, port} = listen_smolnet(stack, :inet6, [])

        server =
          Task.async(fn ->
            {:ok, peer} = :gen_tcp.accept(listener, 5_000)
            _ = :gen_tcp.recv(peer, 0, 5_000)
            :gen_tcp.close(peer)
          end)

        {:ok, sock} = SmolNetTransport.connect({:smolnet, stack, ip, port}, 5_000)
        counter = :atomics.new(1, [])

        # First clock read sets deadline (0 + 10_000 us), second allows chunk 1, third expires before chunk 2.
        SmolNetTransport.put_clock(fn ->
          case :atomics.add_get(counter, 1, 1) do
            1 -> 0
            2 -> 1_000
            _ -> 50_000
          end
        end)

        try do
          two_chunks = :binary.copy(<<1>>, 70_000)
          assert {:error, %Error{reason: :timeout}} = SmolNetTransport.send(sock, two_chunks, 10)
        after
          SmolNetTransport.clear_clock()
        end

        assert {:error, %Error{reason: :closed}} = SmolNetTransport.recv(sock, 1, 100)
        Task.await(server, 5_000)
      end
    end

    describe "mid-stream TLS upgrade and safeguards" do
      test "upgrades with PairRecord, enforces raw passive binary & cb_info, and handles active :ssl messages",
           %{tls: m} do
        stack = start_loopback_stack()
        {listener, ip, port} = listen_smolnet(stack, :inet6, [])
        cb_info = smolnet_cb_info(:inet6)
        parent = self()

        server =
          Task.async(fn ->
            {:ok, peer} = :gen_tcp.accept(listener, 5_000)
            {:ok, "STARTTLS"} = :gen_tcp.recv(peer, 8, 5_000)
            :ok = :gen_tcp.send(peer, "READY")

            {:ok, tls_peer} =
              :ssl.handshake(peer, [{:cb_info, cb_info} | m.server_ssl_opts], 5_000)

            {:ok, "secret"} = :ssl.recv(tls_peer, 6, 5_000)
            :ok = :ssl.send(tls_peer, "reply")
            receive do: (:send_active -> :ok)
            :ok = :ssl.send(tls_peer, "pushed")
            :ssl.close(tls_peer)
          end)

        {:ok, plain} = SmolNetTransport.connect({:smolnet, stack, ip, port}, 5_000)
        assert :ok == SmolNetTransport.send(plain, "STARTTLS")
        assert {:ok, "READY"} == SmolNetTransport.recv(plain, 5, 5_000)

        # Even if active before upgrade, upgrade_tls restores passive raw binary mode
        assert :ok == SmolNetTransport.setopts(plain, active: :once)

        assert {:ok, %SmolNetTransport{mode: :ssl, socket: raw_ssl} = tls_sock} =
                 SmolNetTransport.upgrade_tls(plain, m.pair_record_map, 5_000)

        assert SmolNetTransport.tls?(tls_sock)
        assert {:ok, opts} = :ssl.getopts(raw_ssl, [:mode, :active, :packet])
        assert_raw_passive_binary(opts)

        # Re-upgrading an already-TLS socket raises FunctionClauseError
        assert_raise FunctionClauseError, fn ->
          SmolNetTransport.upgrade_tls(Function.identity(tls_sock), m.pair_record, 5_000)
        end

        assert :ok == SmolNetTransport.send(tls_sock, "secret")
        assert {:ok, "reply"} == SmolNetTransport.recv(tls_sock, 5, 5_000)

        assert {:error, %Error{reason: :transport_error, detail: :etimedout}} ==
                 SmolNetTransport.handle_msg({:ssl_error, raw_ssl, :etimedout}, tls_sock)

        assert :ignore == SmolNetTransport.handle_msg({:tcp, plain.socket, "stale"}, tls_sock)

        receiver =
          spawn_link(fn ->
            receive do
              {:take, handed} ->
                :ok = SmolNetTransport.setopts(handed, active: :once)
                send(parent, :ssl_armed)

                receive do
                  m1 -> send(parent, {:ssl_ev1, SmolNetTransport.handle_msg(m1, handed)})
                end

                :ok = SmolNetTransport.setopts(handed, active: :once)

                receive do
                  m2 -> send(parent, {:ssl_ev2, SmolNetTransport.handle_msg(m2, handed)})
                end
            end
          end)

        assert :ok == SmolNetTransport.controlling_process(tls_sock, receiver)
        send(receiver, {:take, tls_sock})
        assert_receive :ssl_armed, 5_000

        send(server.pid, :send_active)
        assert_receive {:ssl_ev1, {:data, "pushed"}}, 5_000
        assert_receive {:ssl_ev2, :closed}, 5_000

        assert :ok == SmolNetTransport.close(tls_sock)
        assert :ok == SmolNetTransport.close(tls_sock)
        Task.await(server, 5_000)
      end

      test "enforces raw passive binary and cb_info even with noisy prepared :ssl options", %{
        tls: m
      } do
        stack = start_loopback_stack()
        {listener, ip, port} = listen_smolnet(stack, :inet, [])
        cb_info = smolnet_cb_info(:inet)

        server =
          Task.async(fn ->
            {:ok, peer} = :gen_tcp.accept(listener, 5_000)

            {:ok, tls_peer} =
              :ssl.handshake(peer, [{:cb_info, cb_info} | m.server_ssl_opts], 5_000)

            :ok = :ssl.send(tls_peer, <<0, 0, 0, 4, "test">>)
            :ssl.close(tls_peer)
          end)

        {:ok, plain} = SmolNetTransport.connect({:smolnet, stack, ip, port}, 5_000)
        {:ok, ssl_opts} = PairRecord.ssl_options(m.pair_record)

        noisy_opts =
          [
            :list,
            active: true,
            packet: 4,
            header: 2,
            deliver: :port,
            cb_info: {:gen_tcp, :tcp, :tcp_closed, :tcp_error}
          ] ++ ssl_opts

        assert {:ok, %SmolNetTransport{mode: :ssl, socket: raw_ssl} = tls_sock} =
                 SmolNetTransport.upgrade_tls(plain, noisy_opts, 5_000)

        assert {:ok, opts} = :ssl.getopts(raw_ssl, [:mode, :active, :packet, :header])
        assert_raw_passive_binary(opts)
        assert Keyword.fetch!(opts, :header) == 0

        assert {:ok, <<0, 0, 0, 4, "test">>} == SmolNetTransport.recv(tls_sock, 8, 5_000)
        assert :ok == SmolNetTransport.close(tls_sock)
        Task.await(server, 5_000)
      end

      test "rejects paused handshakes, DTLS, unsupported credentials, and redacts sensitive option errors",
           %{tls: m} do
        stack = start_loopback_stack()
        {listener, ip, port} = listen_smolnet(stack, :inet6, [])

        server =
          Task.async(fn ->
            {:ok, peer} = :gen_tcp.accept(listener, 5_000)
            receive do: (:close -> :gen_tcp.close(peer))
          end)

        {:ok, plain} = SmolNetTransport.connect({:smolnet, stack, ip, port}, 5_000)
        {:ok, ssl_opts} = PairRecord.ssl_options(m.pair_record)

        assert_raise ArgumentError, ~r/paused TLS handshakes/, fn ->
          SmolNetTransport.upgrade_tls(plain, [{:handshake, :hello} | ssl_opts], 5_000)
        end

        assert {:error, %Error{reason: :tls_failed, detail: :unsupported_protocol}} =
                 SmolNetTransport.upgrade_tls(plain, [protocol: :dtls] ++ ssl_opts, 5_000)

        for bad_creds <- [:atom, 123, %URI{}] do
          assert {:error, %Error{reason: :tls_failed, detail: :unsupported_credentials}} =
                   SmolNetTransport.upgrade_tls(plain, bad_creds, 5_000)
        end

        secret = "smolnet-super-secret"

        for opts <- [[{:password, secret}, 123], [{:password, secret} | :bad_tail]] do
          err =
            assert_raise ArgumentError, fn -> SmolNetTransport.upgrade_tls(plain, opts, 5_000) end

          assert Exception.message(err) == "invalid :ssl option at index 1"
        end

        assert {:error,
                %Error{reason: :tls_failed, detail: {:options, {:key, :redacted}}} = key_err} =
                 SmolNetTransport.upgrade_tls(plain, [verify: :verify_none, key: secret], 5_000)

        refute String.contains?(Exception.message(key_err), secret)

        assert {:error,
                %Error{reason: :tls_failed, detail: {:options, {:password, :redacted}}} = pw_err} =
                 SmolNetTransport.upgrade_tls(
                   plain,
                   [verify: :verify_none, password: :secret_pw_atom],
                   5_000
                 )

        refute String.contains?(Exception.message(pw_err), "secret_pw_atom")

        badmap_err =
          assert_raise ArgumentError, fn ->
            SmolNetTransport.upgrade_tls(
              plain,
              [verify: :verify_none, certs_keys: [:not_a_map]],
              5_000
            )
          end

        refute String.contains?(Exception.message(badmap_err), "not_a_map")

        assert :ok == SmolNetTransport.close(plain)
        send(server.pid, :close)
        Task.await(server, 5_000)
      end

      test "accepts pinned Apple empty-DN DeviceCertificate and rejects untrusted peer", %{
        empty_dn_tls: m
      } do
        stack = start_loopback_stack()
        {listener, ip, port} = listen_smolnet(stack, :inet6, [])
        cb_info = smolnet_cb_info(:inet6)

        server =
          Task.async(fn ->
            {:ok, p1} = :gen_tcp.accept(listener, 5_000)

            {:ok, tls1} =
              :ssl.handshake(p1, [{:cb_info, cb_info} | m.device_server_ssl_opts], 5_000)

            {:ok, "ping"} = :ssl.recv(tls1, 4, 5_000)
            :ok = :ssl.send(tls1, "pong")
            :ssl.close(tls1)

            {:ok, p2} = :gen_tcp.accept(listener, 5_000)
            _ = :ssl.handshake(p2, [{:cb_info, cb_info} | m.untrusted_server_ssl_opts], 5_000)
          end)

        {:ok, plain1} = SmolNetTransport.connect({:smolnet, stack, ip, port}, 5_000)
        assert {:ok, tls1} = SmolNetTransport.upgrade_tls(plain1, m.pair_record_map, 5_000)
        assert :ok == SmolNetTransport.send(tls1, "ping")
        assert {:ok, "pong"} == SmolNetTransport.recv(tls1, 4, 5_000)
        assert :ok == SmolNetTransport.close(tls1)

        {:ok, plain2} = SmolNetTransport.connect({:smolnet, stack, ip, port}, 5_000)

        capture_log(fn ->
          assert {:error, %Error{reason: :tls_failed}} =
                   SmolNetTransport.upgrade_tls(plain2, m.pair_record, 5_000)

          Task.await(server, 5_000)
        end)

        assert :ok == SmolNetTransport.close(plain2)
      end

      test "returns :tls_failed :timeout when budget expires before handshake and supports TLS 1.3-only options",
           %{tls: m} do
        stack = start_loopback_stack()
        {listener, ip, port} = listen_smolnet(stack, :inet6, [])
        cb_info = smolnet_cb_info(:inet6)

        server =
          Task.async(fn ->
            {:ok, peer} = :gen_tcp.accept(listener, 5_000)

            {:ok, tls_peer} =
              :ssl.handshake(
                peer,
                [{:cb_info, cb_info}, {:versions, [:"tlsv1.3"]} | m.server_ssl_opts],
                5_000
              )

            :ok = :ssl.send(tls_peer, "v13")
            :ssl.close(tls_peer)
          end)

        {:ok, plain} = SmolNetTransport.connect({:smolnet, stack, ip, port}, 5_000)

        # Expire budget right after deadline creation: returns :tls_failed :timeout without closing plain socket
        counter = :atomics.new(1, [])

        SmolNetTransport.put_clock(fn ->
          case :atomics.add_get(counter, 1, 1) do
            1 -> 0
            _ -> 50_000
          end
        end)

        try do
          assert {:error, %Error{reason: :tls_failed, detail: :timeout}} =
                   SmolNetTransport.upgrade_tls(plain, m.pair_record, 10)
        after
          SmolNetTransport.clear_clock()
        end

        # Socket is still open and can upgrade cleanly with TLS 1.3-only options (no reuse_sessions: false injected)
        {:ok, tls13_opts} = PairRecord.ssl_options(m.pair_record, versions: [:"tlsv1.3"])
        assert {:ok, tls_sock} = SmolNetTransport.upgrade_tls(plain, tls13_opts, 5_000)
        assert {:ok, "v13"} == SmolNetTransport.recv(tls_sock, 3, 5_000)
        assert :ok == SmolNetTransport.close(tls_sock)
        Task.await(server, 5_000)
      end
    end

    describe "bounded TLS shutdown" do
      setup %{tls: tls} do
        stack = start_loopback_stack()
        {listener, ip, port} = listen_smolnet(stack, :inet6, [])
        cb_info = smolnet_cb_info(:inet6)
        parent = self()

        server =
          Task.async(fn ->
            {:ok, peer} = :gen_tcp.accept(listener, 5_000)

            {:ok, tls_peer} =
              :ssl.handshake(peer, [{:cb_info, cb_info} | tls.server_ssl_opts], 5_000)

            # Keep OTP from answering the client's close_notify automatically.
            :ok = :inet.setopts(peer, active: false)
            send(parent, :silent)
            receive do: (:close_peer -> :ssl.close(tls_peer, 0))
          end)

        {:ok, plain} = SmolNetTransport.connect({:smolnet, stack, ip, port}, 5_000)
        {:ok, socket} = SmolNetTransport.upgrade_tls(plain, tls.pair_record, 5_000)
        assert_receive :silent, 5_000
        %{socket: socket, server: server}
      end

      for {remaining, expected} <- [{0, 0}, {20, 20}, {100, 50}, {:infinity, 50}] do
        @tag remaining: remaining, expected: expected
        test "bounds TLS shutdown with #{inspect(remaining)} ms remaining", context do
          %{socket: socket, server: server, remaining: remaining, expected: expected} = context

          assert :ok =
                   assert_tls_close(socket, expected, fn ->
                     SmolNetTransport.close(socket, remaining)
                   end)

          assert {:error, %Error{reason: :closed}} = SmolNetTransport.recv(socket, 1, 0)
          send(server.pid, :close_peer)
          Task.await(server, 5_000)
        end
      end

      test "Channel.close/1 limits the wait for a silent SmolNet TLS peer", %{
        socket: socket,
        server: server
      } do
        channel = Channel.new(SmolNetTransport, socket, true)
        assert :ok = assert_tls_close(socket, 50, fn -> Channel.close(channel) end)
        send(server.pid, :close_peer)
        Task.await(server, 5_000)
      end
    end

    defp assert_tls_close(%SmolNetTransport{socket: ssl, transport_socket: tcp}, expected, fun) do
      trace = :trace.session_create(:smolnet_tls_close, self(), [])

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
  else
    describe "optional :smolnet absent" do
      test "reports unavailable, validates arguments first, and returns :smolnet_unavailable" do
        refute SmolNetTransport.available?()

        for bad_endpoint <- [
              {:local, "/var/run/usbmuxd"},
              {:tcp, "127.0.0.1", 80},
              {:smolnet, :placeholder, "127.0.0.1", 80},
              {:smolnet, :placeholder, @ipv4, 0},
              {:smolnet, :placeholder, {999, 0, 0, 1}, 80}
            ] do
          assert_raise ArgumentError, fn -> SmolNetTransport.connect(bad_endpoint, 1_000) end
        end

        timeout_err =
          assert_raise ArgumentError, fn ->
            SmolNetTransport.connect({:smolnet, :placeholder, @ipv6, 80}, :"secret-timeout")
          end

        assert Exception.message(timeout_err) == "invalid timeout"
        refute Exception.message(timeout_err) =~ "secret-timeout"

        assert {:error, %Error{reason: :transport_error, detail: :smolnet_unavailable}} =
                 SmolNetTransport.connect({:smolnet, :placeholder, @ipv6, 80}, 1_000)
      end
    end
  end
end
