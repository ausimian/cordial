defmodule Cordial.Transport.PairRecordTest do
  use ExUnit.Case, async: true

  alias Cordial.Error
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
      refute Keyword.has_key?(from_struct, :verify_fun)

      assert {:ok, verify_none} = PairRecord.ssl_options(record, verify: :verify_none)
      assert Keyword.fetch!(verify_none, :verify) == :verify_none
      refute Keyword.has_key?(verify_none, :verify_fun)
    end

    test "attaches 4-arity pinning verify_fun only for empty-DN DeviceCertificate without verification policy overrides",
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
        [signature_algs_cert: [:rsa_pss_rsae_sha256]]
      ]

      for override <- policy_overrides do
        assert {:ok, overridden} = PairRecord.ssl_options(record, override)
        refute Keyword.has_key?(overridden, :verify_fun)
      end
    end

    test "rejects invalid credentials and non-keyword extra options", %{rsa: m} do
      {:ok, record} = PairRecord.from_map(base_map(m))

      assert {:error, %Error{reason: :invalid_option, detail: :ssl_options} = opt_err} =
               PairRecord.ssl_options(record, [{:password, "secret"}, :bad])

      refute String.contains?(Exception.message(opt_err), "secret")
      assert {:error, %Error{reason: :invalid_pair_record}} = PairRecord.ssl_options(:invalid)
    end
  end
end
