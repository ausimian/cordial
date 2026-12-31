defmodule Cordial.Transport.PairRecordTest do
  use ExUnit.Case, async: true

  import ExUnit.CaptureLog

  alias Cordial.Error
  alias Cordial.Test.Sync
  alias Cordial.Transport.PairRecord

  setup_all do
    {:ok,
     rsa: generate_materials({:rsa, 2048, 65_537}),
     ec: generate_materials({:namedCurve, :secp256r1})}
  end

  defp generate_materials(key_spec) do
    ec_opts = [key: {:namedCurve, :secp256r1}, digest: :sha256]
    root = :public_key.pkix_test_root_cert("Cordial Test Root", ec_opts)

    conf =
      :public_key.pkix_test_data(%{
        server_chain: %{root: root, intermediates: [], peer: ec_opts},
        client_chain: %{root: root, intermediates: [], peer: [key: key_spec]}
      })

    host_cert_der = Keyword.fetch!(conf.client_config, :cert)
    {key_type, key_der} = Keyword.fetch!(conf.client_config, :key)
    root_cert_der = root.cert

    host_cert_pem = :public_key.pem_encode([{:Certificate, host_cert_der, :not_encrypted}])
    host_key_pem = :public_key.pem_encode([{key_type, key_der, :not_encrypted}])
    root_cert_pem = :public_key.pem_encode([{:Certificate, root_cert_der, :not_encrypted}])

    %{
      host_cert_der: host_cert_der,
      host_key: {key_type, key_der},
      root_cert_der: root_cert_der,
      host_cert_pem: host_cert_pem,
      host_key_pem: host_key_pem,
      root_cert_pem: root_cert_pem
    }
  end

  defp base_map(m, opts \\ []) do
    wrap? = Keyword.get(opts, :wrap_data, true)
    format = Keyword.get(opts, :format, :pem)

    {host_cert, host_key, root_cert} =
      case format do
        :pem ->
          {m.host_cert_pem, m.host_key_pem, m.root_cert_pem}

        :der ->
          {_type, key_der} = m.host_key
          {m.host_cert_der, key_der, m.root_cert_der}
      end

    wrap = fn bin -> if wrap?, do: Pealist.Data.new(bin), else: bin end

    %{
      "HostCertificate" => wrap.(host_cert),
      "HostPrivateKey" => wrap.(host_key),
      "RootCertificate" => wrap.(root_cert),
      "HostID" => "HOST-UUID-1234",
      "SystemBUID" => "BUID-UUID-5678",
      "DeviceCertificate" => wrap.(m.host_cert_pem)
    }
  end

  describe "from_map/1" do
    test "extracts and decodes PEM credentials wrapped in Pealist.Data after XML plist round-trip",
         %{rsa: m} do
      {:ok, xml} = Pealist.encode_xml(base_map(m))
      {:ok, decoded_map} = Pealist.decode(xml)

      assert {:ok, %PairRecord{} = record} = PairRecord.from_map(decoded_map)
      assert record.host_id == "HOST-UUID-1234"
      assert record.system_buid == "BUID-UUID-5678"
      assert record.host_certificate == m.host_cert_der
      assert record.host_private_key == m.host_key
      assert record.root_certificate == m.root_cert_der
      assert record.device_certificate == m.host_cert_der

      assert {:ok, %PairRecord{device_certificate: nil}} =
               PairRecord.from_map(Map.delete(decoded_map, "DeviceCertificate"))

      assert {:error,
              %Error{
                reason: :invalid_pair_record,
                detail: {:invalid_certificate, "DeviceCertificate"}
              }} =
               PairRecord.from_map(Map.put(decoded_map, "DeviceCertificate", <<1, 2, 3>>))
    end

    test "accepts raw PEM binaries without Pealist.Data wrapping", %{rsa: m} do
      assert {:ok, %PairRecord{} = record} =
               PairRecord.from_map(base_map(m, wrap_data: false, format: :pem))

      assert record.host_certificate == m.host_cert_der
      assert record.host_private_key == m.host_key
      assert record.root_certificate == m.root_cert_der
    end

    test "decodes raw DER certificates and RSA/EC/PKCS#8 private keys", %{
      rsa: rsa_m,
      ec: ec_m
    } do
      assert {:ok, rsa_rec} = PairRecord.from_map(base_map(rsa_m, wrap_data: false, format: :der))
      assert rsa_rec.host_private_key == rsa_m.host_key

      assert {:ok, ec_rec} = PairRecord.from_map(base_map(ec_m, wrap_data: true, format: :der))
      assert ec_rec.host_private_key == ec_m.host_key

      {:RSAPrivateKey, rsa_der} = rsa_m.host_key
      rsa_key_rec = :public_key.der_decode(:RSAPrivateKey, rsa_der)
      pkcs8_der = :public_key.der_encode(:PrivateKeyInfo, rsa_key_rec)
      pkcs8_pem = :public_key.pem_encode([{:PrivateKeyInfo, pkcs8_der, :not_encrypted}])

      pkcs8_pem_map = Map.put(base_map(rsa_m), "HostPrivateKey", Pealist.Data.new(pkcs8_pem))
      assert {:ok, pkcs8_pem_rec} = PairRecord.from_map(pkcs8_pem_map)
      assert pkcs8_pem_rec.host_private_key == {:PrivateKeyInfo, pkcs8_der}

      pkcs8_der_map = Map.put(base_map(rsa_m), "HostPrivateKey", pkcs8_der)
      assert {:ok, pkcs8_der_rec} = PairRecord.from_map(pkcs8_der_map)
      assert pkcs8_der_rec.host_private_key == {:PrivateKeyInfo, pkcs8_der}
    end

    test "rejects missing or invalid required fields", %{rsa: m} do
      valid = base_map(m)

      for field <- [
            "HostID",
            "SystemBUID",
            "HostCertificate",
            "HostPrivateKey",
            "RootCertificate"
          ] do
        assert {:error, %Error{reason: :invalid_pair_record, detail: {:missing_field, ^field}}} =
                 PairRecord.from_map(Map.delete(valid, field))
      end

      assert {:error, %Error{reason: :invalid_pair_record, detail: {:invalid_field, "HostID"}}} =
               PairRecord.from_map(Map.put(valid, "HostID", ""))

      assert {:error,
              %Error{reason: :invalid_pair_record, detail: {:invalid_field, "SystemBUID"}}} =
               PairRecord.from_map(Map.put(valid, "SystemBUID", Pealist.Data.new("buid")))

      assert {:error, %Error{reason: :invalid_pair_record}} = PairRecord.from_map(:not_a_map)
    end

    test "rejects corrupt PEM/DER, swapped cert/key, and encrypted private keys", %{rsa: m} do
      valid = base_map(m)

      corrupt_pem = "-----BEGIN CERTIFICATE-----\n!!!not-base64!!!\n-----END CERTIFICATE-----\n"
      garbage_der = <<1, 2, 3, 4, 5>>

      assert {:error,
              %Error{
                reason: :invalid_pair_record,
                detail: {:invalid_certificate, "HostCertificate"}
              }} =
               PairRecord.from_map(Map.put(valid, "HostCertificate", corrupt_pem))

      assert {:error,
              %Error{
                reason: :invalid_pair_record,
                detail: {:invalid_certificate, "RootCertificate"}
              }} =
               PairRecord.from_map(Map.put(valid, "RootCertificate", garbage_der))

      # Key passed in certificate field and vice versa
      assert {:error,
              %Error{
                reason: :invalid_pair_record,
                detail: {:invalid_certificate, "HostCertificate"}
              }} =
               PairRecord.from_map(Map.put(valid, "HostCertificate", m.host_key_pem))

      assert {:error,
              %Error{
                reason: :invalid_pair_record,
                detail: {:invalid_private_key, "HostPrivateKey"}
              }} =
               PairRecord.from_map(Map.put(valid, "HostPrivateKey", m.host_cert_pem))

      assert {:error,
              %Error{
                reason: :invalid_pair_record,
                detail: {:invalid_private_key, "HostPrivateKey"}
              }} =
               PairRecord.from_map(Map.put(valid, "HostPrivateKey", garbage_der))

      encrypted_pem =
        "-----BEGIN RSA PRIVATE KEY-----\n" <>
          "Proc-Type: 4,ENCRYPTED\n" <>
          "DEK-Info: AES-128-CBC,0123456789ABCDEF0123456789ABCDEF\n\n" <>
          "YWJj\n" <>
          "-----END RSA PRIVATE KEY-----\n"

      assert {:error,
              %Error{
                reason: :invalid_pair_record,
                detail: {:encrypted_private_key, "HostPrivateKey"}
              }} = PairRecord.from_map(Map.put(valid, "HostPrivateKey", encrypted_pem))

      encrypted_pkcs8_pem =
        "-----BEGIN ENCRYPTED PRIVATE KEY-----\nYWJj\n-----END ENCRYPTED PRIVATE KEY-----\n"

      assert {:error,
              %Error{
                reason: :invalid_pair_record,
                detail: {:encrypted_private_key, "HostPrivateKey"}
              }} = PairRecord.from_map(Map.put(valid, "HostPrivateKey", encrypted_pkcs8_pem))

      encrypted_pkcs8_with_proc_type_pem =
        "-----BEGIN ENCRYPTED PRIVATE KEY-----\n" <>
          "Proc-Type: 4,ENCRYPTED\n" <>
          "DEK-Info: AES-128-CBC,0123456789ABCDEF0123456789ABCDEF\n\n" <>
          "YWJj\n" <>
          "-----END ENCRYPTED PRIVATE KEY-----\n"

      assert {:error,
              %Error{
                reason: :invalid_pair_record,
                detail: {:encrypted_private_key, "HostPrivateKey"}
              }} =
               PairRecord.from_map(
                 Map.put(valid, "HostPrivateKey", encrypted_pkcs8_with_proc_type_pem)
               )

      malformed_encrypted_pem =
        "-----BEGIN RSA PRIVATE KEY-----\n" <>
          "Proc-Type: 4,ENCRYPTED\n\n" <>
          "YWJj\n" <>
          "-----END RSA PRIVATE KEY-----\n"

      assert {:error,
              %Error{
                reason: :invalid_pair_record,
                detail: {:encrypted_private_key, "HostPrivateKey"}
              }} = PairRecord.from_map(Map.put(valid, "HostPrivateKey", malformed_encrypted_pem))

      # Real encrypted PEM keys encoded via :public_key
      ec_key = :public_key.generate_key({:namedCurve, :secp256r1})
      iv = :crypto.strong_rand_bytes(16)

      real_trad_encrypted_pem =
        :public_key.pem_encode([
          :public_key.pem_entry_encode(:ECPrivateKey, ec_key, {{~c"AES-128-CBC", iv}, ~c"secret"})
        ])

      assert {:error,
              %Error{
                reason: :invalid_pair_record,
                detail: {:encrypted_private_key, "HostPrivateKey"}
              }} = PairRecord.from_map(Map.put(valid, "HostPrivateKey", real_trad_encrypted_pem))

      pbes2_params =
        {:"PBES2-params",
         {:"PBES2-params_keyDerivationFunc", {1, 2, 840, 113_549, 1, 5, 12},
          {:"PBKDF2-params", {:specified, :crypto.strong_rand_bytes(16)}, 2048, :asn1_NOVALUE,
           {:"PBKDF2-params_prf", {1, 2, 840, 113_549, 2, 9}, {:asn1_OPENTYPE, <<5, 0>>}}}},
         {:"PBES2-params_encryptionScheme", {2, 16, 840, 1, 101, 3, 4, 1, 2},
          {:asn1_OPENTYPE, <<4, 16, iv::binary>>}}}

      real_pkcs8_encrypted_pem =
        :public_key.pem_encode([
          :public_key.pem_entry_encode(
            :PrivateKeyInfo,
            ec_key,
            {{~c"AES-128-CBC", pbes2_params}, ~c"secret"}
          )
        ])

      assert {:error,
              %Error{
                reason: :invalid_pair_record,
                detail: {:encrypted_private_key, "HostPrivateKey"}
              }} = PairRecord.from_map(Map.put(valid, "HostPrivateKey", real_pkcs8_encrypted_pem))

      # Non-key certificate PEM with stray encrypted header text stays :invalid_private_key
      cert_with_stray_proc_type = "Proc-Type: 4,ENCRYPTED\n" <> m.host_cert_pem

      assert {:error,
              %Error{
                reason: :invalid_pair_record,
                detail: {:invalid_private_key, "HostPrivateKey"}
              }} =
               PairRecord.from_map(Map.put(valid, "HostPrivateKey", cert_with_stray_proc_type))

      cert_with_stray_begin_text =
        "# -----BEGIN ENCRYPTED PRIVATE KEY-----\n" <> m.host_cert_pem

      assert {:error,
              %Error{
                reason: :invalid_pair_record,
                detail: {:invalid_private_key, "HostPrivateKey"}
              }} =
               PairRecord.from_map(Map.put(valid, "HostPrivateKey", cert_with_stray_begin_text))

      cert_with_inline_proc_type =
        "-----BEGIN CERTIFICATE-----\n" <>
          "Proc-Type: 4,ENCRYPTED\n" <>
          "DEK-Info: AES-128-CBC,0123456789ABCDEF0123456789ABCDEF\n\n" <>
          "YWJj\n" <>
          "-----END CERTIFICATE-----\n"

      assert {:error,
              %Error{
                reason: :invalid_pair_record,
                detail: {:invalid_private_key, "HostPrivateKey"}
              }} =
               PairRecord.from_map(Map.put(valid, "HostPrivateKey", cert_with_inline_proc_type))

      # Multiple PEM entries and non-atom OpenSSH PEM types stay :invalid_private_key
      cert_and_encrypted_key = m.host_cert_pem <> "\n" <> real_trad_encrypted_pem

      assert {:error,
              %Error{
                reason: :invalid_pair_record,
                detail: {:invalid_private_key, "HostPrivateKey"}
              }} = PairRecord.from_map(Map.put(valid, "HostPrivateKey", cert_and_encrypted_key))

      openssh_key_pem =
        "-----BEGIN OPENSSH PRIVATE KEY-----\nYWJj\n-----END OPENSSH PRIVATE KEY-----\n"

      assert {:error,
              %Error{
                reason: :invalid_pair_record,
                detail: {:invalid_private_key, "HostPrivateKey"}
              }} = PairRecord.from_map(Map.put(valid, "HostPrivateKey", openssh_key_pem))
    end
  end

  describe "ssl_options/2" do
    test "builds :ssl client options from a %PairRecord{} or raw map and leaves conventional roots on OTP default verification",
         %{rsa: m} do
      raw_map = base_map(m)
      {:ok, record} = PairRecord.from_map(raw_map)

      assert {:ok, from_struct} = PairRecord.ssl_options(record)
      assert {:ok, from_map} = PairRecord.ssl_options(raw_map)
      assert from_struct == from_map

      assert Keyword.fetch!(from_struct, :cert) == m.host_cert_der
      assert Keyword.fetch!(from_struct, :key) == m.host_key
      assert Keyword.fetch!(from_struct, :cacerts) == [m.root_cert_der]
      assert Keyword.fetch!(from_struct, :verify) == :verify_peer
      assert Keyword.fetch!(from_struct, :server_name_indication) == :disable
      assert Keyword.fetch!(from_struct, :reuse_sessions) == false
      assert Keyword.fetch!(from_struct, :session_tickets) == :disabled
      refute Keyword.has_key?(from_struct, :verify_fun)

      assert {:ok, verify_none} = PairRecord.ssl_options(record, verify: :verify_none)
      assert Keyword.fetch!(verify_none, :verify) == :verify_none
      assert Keyword.fetch!(verify_none, :reuse_sessions) == false
      assert Keyword.fetch!(verify_none, :session_tickets) == :disabled
      refute Keyword.has_key?(verify_none, :verify_fun)

      # TLS 1.3-only omits :reuse_sessions (OTP rejects :reuse_sessions without TLS <= 1.2)
      assert {:ok, tls13_only} = PairRecord.ssl_options(record, versions: [:"tlsv1.3"])
      refute Keyword.has_key?(tls13_only, :reuse_sessions)
      assert Keyword.fetch!(tls13_only, :session_tickets) == :disabled

      # TLS 1.2-only and DTLS omit :session_tickets (OTP 25 rejects it without TLS 1.3)
      assert {:ok, tls12_only} = PairRecord.ssl_options(record, versions: [:"tlsv1.2"])
      assert Keyword.fetch!(tls12_only, :reuse_sessions) == false
      refute Keyword.has_key?(tls12_only, :session_tickets)

      assert {:ok, dtls_opts} = PairRecord.ssl_options(record, protocol: :dtls)
      assert Keyword.fetch!(dtls_opts, :reuse_sessions) == false
      refute Keyword.has_key?(dtls_opts, :session_tickets)

      # Caller can explicitly enable session reuse on conventional pair records
      assert {:ok, explicit_reuse} = PairRecord.ssl_options(record, reuse_sessions: true)
      assert Keyword.fetch!(explicit_reuse, :reuse_sessions) == true
    end

    test "attaches 4-arity pinning verify_fun only for empty-DN DeviceCertificate without verification policy or resumption overrides",
         %{rsa: m} do
      key = :public_key.generate_key({:namedCurve, :secp256r1})
      {:ECPrivateKey, _ver, _priv, params, pub_bytes, _attrs} = key
      empty_dn = {:rdnSequence, []}
      sig_alg = {:SignatureAlgorithm, {1, 2, 840, 10_045, 4, 3, 2}, :asn1_NOVALUE}

      device_tbs =
        {:OTPTBSCertificate, :v3, 0, sig_alg, empty_dn,
         {:Validity, {:utcTime, ~c"250101000000Z"}, {:utcTime, ~c"350101000000Z"}}, empty_dn,
         {:OTPSubjectPublicKeyInfo, {:PublicKeyAlgorithm, {1, 2, 840, 10_045, 2, 1}, params},
          {:ECPoint, pub_bytes}}, :asn1_NOVALUE, :asn1_NOVALUE,
         [{:Extension, {2, 5, 29, 19}, true, {:BasicConstraints, false, :asn1_NOVALUE}}]}

      empty_dn_device_der = :public_key.pkix_sign(device_tbs, key)
      {:ok, base_record} = PairRecord.from_map(base_map(m))
      record = %{base_record | device_certificate: empty_dn_device_der}

      assert {:ok, default_opts} = PairRecord.ssl_options(record)
      assert {verify_fun, pinned_der} = Keyword.fetch!(default_opts, :verify_fun)
      assert is_function(verify_fun, 4)
      assert pinned_der == empty_dn_device_der
      assert Keyword.fetch!(default_opts, :reuse_sessions) == false
      assert Keyword.fetch!(default_opts, :session_tickets) == :disabled

      # Version-aware reuse_sessions / session_tickets handling while keeping pinning active
      assert {:ok, tls12_opts} = PairRecord.ssl_options(record, versions: [:"tlsv1.2"])
      assert Keyword.fetch!(tls12_opts, :reuse_sessions) == false
      refute Keyword.has_key?(tls12_opts, :session_tickets)
      assert Keyword.has_key?(tls12_opts, :verify_fun)

      assert {:ok, tls13_opts} = PairRecord.ssl_options(record, versions: [:"tlsv1.3"])
      refute Keyword.has_key?(tls13_opts, :reuse_sessions)
      assert Keyword.fetch!(tls13_opts, :session_tickets) == :disabled
      assert Keyword.has_key?(tls13_opts, :verify_fun)

      assert {:ok, last_tls13_opts} =
               PairRecord.ssl_options(record, versions: [:"tlsv1.2"], versions: [:"tlsv1.3"])

      refute Keyword.has_key?(last_tls13_opts, :reuse_sessions)
      assert Keyword.fetch!(last_tls13_opts, :session_tickets) == :disabled
      assert Keyword.has_key?(last_tls13_opts, :verify_fun)

      assert {:ok, last_tls12_opts} =
               PairRecord.ssl_options(record, versions: [:"tlsv1.3"], versions: [:"tlsv1.2"])

      assert Keyword.fetch!(last_tls12_opts, :reuse_sessions) == false
      refute Keyword.has_key?(last_tls12_opts, :session_tickets)
      assert Keyword.has_key?(last_tls12_opts, :verify_fun)

      # Explicit disabled resumption options preserve pinning (including last-wins duplicates)
      for keep_pin_opts <- [
            [reuse_sessions: false],
            [reuse_sessions: true, reuse_sessions: false],
            [session_tickets: :disabled],
            [session_tickets: :auto, session_tickets: :disabled]
          ] do
        assert {:ok, kept} = PairRecord.ssl_options(record, keep_pin_opts)
        assert Keyword.has_key?(kept, :verify_fun)
      end

      # Never pin if device_certificate is nil or identical to root_certificate
      assert {:ok, no_dev_opts} = PairRecord.ssl_options(%{record | device_certificate: nil})
      refute Keyword.has_key?(no_dev_opts, :verify_fun)

      assert {:ok, same_as_root_opts} =
               PairRecord.ssl_options(%{record | root_certificate: empty_dn_device_der})

      refute Keyword.has_key?(same_as_root_opts, :verify_fun)

      custom_verify = {fn _cert, _event, state -> {:valid, state} end, :custom}
      assert {:ok, with_custom_verify} = PairRecord.ssl_options(record, verify_fun: custom_verify)
      assert Keyword.fetch!(with_custom_verify, :verify_fun) == custom_verify

      policy_overrides = [
        [verify: :verify_none],
        [cacerts: [m.host_cert_der]],
        [cacertfile: ~c"/tmp/ca.pem"],
        [crl_check: true],
        [crl_check: false, crl_check: true],
        [stapling: :staple],
        [stapling: %{}],
        [server_name_indication: ~c"device.local"],
        [
          customize_hostname_check: [
            match_fun: :public_key.pkix_verify_hostname_match_fun(:https)
          ]
        ],
        [signature_algs_cert: [:rsa_pss_rsae_sha256]],
        [reuse_sessions: true],
        [reuse_sessions: :save],
        [reuse_sessions: false, reuse_sessions: true],
        [reuse_session: <<1, 2, 3>>],
        [session_tickets: :auto],
        [session_tickets: :manual],
        [session_tickets: :disabled, session_tickets: :auto],
        [use_ticket: [<<1, 2, 3>>]]
      ]

      for override <- policy_overrides do
        assert {:ok, overridden} = PairRecord.ssl_options(record, override)
        refute Keyword.has_key?(overridden, :verify_fun)
      end
    end

    test "disables TLS 1.2 session resumption on shared local endpoint so DeviceCertificate pinning is enforced on every handshake" do
      %{
        record_dev1: record_dev1,
        record_dev2: record_dev2,
        dev1_server_opts: dev1_server_opts
      } = empty_dn_pair_materials()

      path = Sync.temp_socket_path("cordial_pair_tls12")
      File.rm(path)
      on_exit(fn -> File.rm(path) end)

      {:ok, listen} =
        :gen_tcp.listen(0, [:binary, {:ifaddr, {:local, path}}, {:active, false}, {:packet, :raw}])

      on_exit(fn -> :gen_tcp.close(listen) end)

      server_tls12_opts = dev1_server_opts ++ [versions: [:"tlsv1.2"]]

      server =
        Task.async(fn ->
          # 1. Control conn 1 (resumption enabled): succeeds and caches session
          {:ok, peer1} = :gen_tcp.accept(listen, 5_000)
          {:ok, tls1} = :ssl.handshake(peer1, server_tls12_opts, 5_000)
          :ok = :ssl.send(tls1, "ok")
          :ssl.close(tls1)

          # 2. Control conn 2 (resumption enabled, different pin): resumes cached session
          {:ok, peer2} = :gen_tcp.accept(listen, 5_000)
          {:ok, tls2} = :ssl.handshake(peer2, server_tls12_opts, 5_000)
          :ok = :ssl.send(tls2, "ok")
          :ssl.close(tls2)

          # 3. Actual conn 3 (PairRecord.ssl_options with dev2 pin): fresh handshake rejected
          {:ok, peer3} = :gen_tcp.accept(listen, 5_000)
          _ = :ssl.handshake(peer3, server_tls12_opts, 5_000)

          # 4. Actual conn 4 (PairRecord.ssl_options with dev1 pin): fresh handshake with new session ID
          {:ok, peer4} = :gen_tcp.accept(listen, 5_000)
          {:ok, tls4} = :ssl.handshake(peer4, server_tls12_opts, 5_000)
          :ok = :ssl.send(tls4, "ok")
          :ssl.close(tls4)
        end)

      {:ok, dev1_opts} = PairRecord.ssl_options(record_dev1, versions: [:"tlsv1.2"])
      {:ok, dev2_opts} = PairRecord.ssl_options(record_dev2, versions: [:"tlsv1.2"])

      client_tcp_opts = [:binary, active: false, packet: :raw]

      # Control: stripping :reuse_sessions restores OTP's default TLS 1.2 session reuse,
      # proving our shared Unix socket endpoint caches and resumes sessions while skipping verify_fun.
      {:ok, tcp1} = :gen_tcp.connect({:local, path}, 0, client_tcp_opts)

      {:ok, ssl1} =
        :ssl.connect(
          tcp1,
          client_tcp_opts ++ Keyword.delete(dev1_opts, :reuse_sessions),
          5_000
        )

      {:ok, [session_id: cached_sid]} = :ssl.connection_information(ssl1, [:session_id])
      assert byte_size(cached_sid) > 0
      assert {:ok, "ok"} == :ssl.recv(ssl1, 2, 5_000)
      :ssl.close(ssl1)

      {:ok, tcp2} = :gen_tcp.connect({:local, path}, 0, client_tcp_opts)

      {:ok, ssl2} =
        :ssl.connect(
          tcp2,
          client_tcp_opts ++ Keyword.delete(dev2_opts, :reuse_sessions),
          5_000
        )

      {:ok, [session_id: resumed_sid]} = :ssl.connection_information(ssl2, [:session_id])
      assert resumed_sid == cached_sid
      assert {:ok, "ok"} == :ssl.recv(ssl2, 2, 5_000)
      :ssl.close(ssl2)

      # With unmodified PairRecord.ssl_options/2, the cached session for {:local, path} is
      # never resumed: dev2 pin rejects dev1's cert in a fresh handshake.
      capture_log(fn ->
        {:ok, tcp3} = :gen_tcp.connect({:local, path}, 0, client_tcp_opts)

        assert {:error, {:tls_alert, {:bad_certificate, _}}} =
                 :ssl.connect(tcp3, client_tcp_opts ++ dev2_opts, 5_000)

        :gen_tcp.close(tcp3)
      end)

      # Matching dev1 pin also negotiates a fresh session (new session ID) rather than resuming.
      {:ok, tcp4} = :gen_tcp.connect({:local, path}, 0, client_tcp_opts)
      {:ok, ssl4} = :ssl.connect(tcp4, client_tcp_opts ++ dev1_opts, 5_000)
      {:ok, [session_id: fresh_sid]} = :ssl.connection_information(ssl4, [:session_id])
      assert fresh_sid != cached_sid
      assert {:ok, "ok"} == :ssl.recv(ssl4, 2, 5_000)
      :ssl.close(ssl4)

      Task.await(server, 5_000)
    end

    test "supports TLS 1.3-only options without incompatible reuse_sessions and enforces pinning" do
      %{
        record_dev1: record_dev1,
        record_dev2: record_dev2,
        dev1_server_opts: dev1_server_opts
      } = empty_dn_pair_materials()

      {:ok, listen} =
        :ssl.listen(
          0,
          dev1_server_opts ++
            [
              ip: {127, 0, 0, 1},
              versions: [:"tlsv1.3"],
              session_tickets: :stateless
            ]
        )

      {:ok, {_ip, port}} = :ssl.sockname(listen)
      on_exit(fn -> :ssl.close(listen) end)

      server =
        Task.async(fn ->
          {:ok, t1} = :ssl.transport_accept(listen, 5_000)
          {:ok, tls1} = :ssl.handshake(t1, 5_000)
          :ok = :ssl.send(tls1, "ok")
          :ssl.close(tls1)

          {:ok, t2} = :ssl.transport_accept(listen, 5_000)
          _ = :ssl.handshake(t2, 5_000)
        end)

      {:ok, dev1_opts} = PairRecord.ssl_options(record_dev1, versions: [:"tlsv1.3"])
      {:ok, dev2_opts} = PairRecord.ssl_options(record_dev2, versions: [:"tlsv1.3"])
      client_opts = [:binary, active: false, packet: :raw]

      assert {:ok, ssl1} = :ssl.connect({127, 0, 0, 1}, port, client_opts ++ dev1_opts, 5_000)
      assert {:ok, "ok"} == :ssl.recv(ssl1, 2, 5_000)
      :ssl.close(ssl1)

      capture_log(fn ->
        assert {:error, {:tls_alert, {:bad_certificate, _}}} =
                 :ssl.connect({127, 0, 0, 1}, port, client_opts ++ dev2_opts, 5_000)
      end)

      Task.await(server, 5_000)
    end

    test "rejects invalid credentials and non-keyword extra options", %{rsa: m} do
      {:ok, record} = PairRecord.from_map(base_map(m))

      opt_err =
        assert_raise ArgumentError, fn ->
          PairRecord.ssl_options(record, [{:password, "secret"}, :bad])
        end

      refute String.contains?(Exception.message(opt_err), "secret")
      assert {:error, %Error{reason: :invalid_pair_record}} = PairRecord.ssl_options(:invalid)
    end
  end

  defp empty_dn_pair_materials do
    curve = {:namedCurve, :secp256r1}
    root_key = :public_key.generate_key(curve)
    host_key = :public_key.generate_key(curve)
    dev1_key = :public_key.generate_key(curve)
    dev2_key = :public_key.generate_key(curve)

    sig_alg = {:SignatureAlgorithm, {1, 2, 840, 10_045, 4, 3, 2}, :asn1_NOVALUE}
    empty_dn = {:rdnSequence, []}

    ec_spki = fn {:ECPrivateKey, _ver, _priv, params, pub_bytes, _attrs} ->
      {:OTPSubjectPublicKeyInfo, {:PublicKeyAlgorithm, {1, 2, 840, 10_045, 2, 1}, params},
       {:ECPoint, pub_bytes}}
    end

    sign_cert = fn serial, key, signer_key, ca? ->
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
         {:Validity, {:utcTime, ~c"250101000000Z"}, {:utcTime, ~c"350101000000Z"}}, empty_dn,
         ec_spki.(key), :asn1_NOVALUE, :asn1_NOVALUE, exts}

      :public_key.pkix_sign(tbs, signer_key)
    end

    root_cert = sign_cert.(0, root_key, root_key, true)
    host_cert = sign_cert.(0, host_key, root_key, false)
    dev1_cert = sign_cert.(1, dev1_key, root_key, false)
    dev2_cert = sign_cert.(2, dev2_key, root_key, false)

    host_key_der = :public_key.der_encode(:ECPrivateKey, host_key)
    dev1_key_der = :public_key.der_encode(:ECPrivateKey, dev1_key)

    base_record = %PairRecord{
      host_id: "HOST-UUID-PIN",
      system_buid: "BUID-UUID-PIN",
      host_certificate: host_cert,
      host_private_key: {:ECPrivateKey, host_key_der},
      root_certificate: root_cert,
      device_certificate: dev1_cert
    }

    %{
      record_dev1: base_record,
      record_dev2: %{base_record | device_certificate: dev2_cert},
      dev1_server_opts: [
        cert: dev1_cert,
        key: {:ECPrivateKey, dev1_key_der},
        active: false,
        packet: :raw,
        mode: :binary
      ]
    }
  end
end
