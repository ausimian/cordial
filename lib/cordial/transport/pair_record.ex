defmodule Cordial.Transport.PairRecord do
  @moduledoc """
  Extracts and decodes `usbmuxd` pair record credentials into `:ssl` client
  options for `lockdownd` and TLS-enabled iOS device services.

  Accepts pair record maps decoded via `Pealist` (`%Pealist.Data{}` values) as
  well as raw PEM or DER binaries for certificates and private keys.
  """

  use Cordial.Boundary,
    top_level?: true,
    deps: [Cordial.Error],
    exports: []

  alias Cordial.Error

  @private_key_types [:PrivateKeyInfo, :RSAPrivateKey, :ECPrivateKey, :DSAPrivateKey]
  @empty_dn {:rdnSequence, []}
  @pin_disabling_opts [
    :verify_fun,
    :cacerts,
    :cacertfile,
    :customize_hostname_check,
    :signature_algs_cert,
    :signature_algs,
    :partial_chain,
    :cert_policy_opts,
    :reuse_session,
    :use_ticket
  ]

  @type key_type :: :PrivateKeyInfo | :RSAPrivateKey | :ECPrivateKey | :DSAPrivateKey
  @type private_key :: {key_type(), binary()}

  @type t :: %__MODULE__{
          host_id: String.t(),
          system_buid: String.t(),
          host_certificate: binary(),
          host_private_key: private_key(),
          root_certificate: binary(),
          device_certificate: binary() | nil
        }

  @enforce_keys [
    :host_id,
    :system_buid,
    :host_certificate,
    :host_private_key,
    :root_certificate
  ]
  defstruct [
    :host_id,
    :system_buid,
    :host_certificate,
    :host_private_key,
    :root_certificate,
    :device_certificate
  ]

  @doc """
  Extracts `HostCertificate`, `HostPrivateKey`, `RootCertificate`, `HostID`,
  `SystemBUID`, and optional `DeviceCertificate` from a `usbmuxd` pair record
  map, decoding PEM or DER certificates and private keys via `:public_key`.
  """
  @spec from_map(map()) :: {:ok, t()} | {:error, Error.t()}
  def from_map(map) when is_map(map) and not is_struct(map) do
    with {:ok, host_id} <- fetch_string(map, "HostID"),
         {:ok, system_buid} <- fetch_string(map, "SystemBUID"),
         {:ok, host_cert_bin} <- fetch_bytes(map, "HostCertificate"),
         {:ok, host_key_bin} <- fetch_bytes(map, "HostPrivateKey"),
         {:ok, root_cert_bin} <- fetch_bytes(map, "RootCertificate"),
         {:ok, host_certificate} <- decode_certificate(host_cert_bin, "HostCertificate"),
         {:ok, host_private_key} <- decode_private_key(host_key_bin, "HostPrivateKey"),
         {:ok, root_certificate} <- decode_certificate(root_cert_bin, "RootCertificate"),
         {:ok, device_certificate} <- fetch_optional_certificate(map, "DeviceCertificate") do
      {:ok,
       %__MODULE__{
         host_id: host_id,
         system_buid: system_buid,
         host_certificate: host_certificate,
         host_private_key: host_private_key,
         root_certificate: root_certificate,
         device_certificate: device_certificate
       }}
    end
  end

  def from_map(_other) do
    {:error, Error.new(:invalid_pair_record, :expected_map)}
  end

  @doc """
  Builds `:ssl` client options from a `%Cordial.Transport.PairRecord{}` or raw
  `usbmuxd` pair record map.

  Defaults to `:verify_peer` against the pair record's `RootCertificate` with
  `server_name_indication: :disable` (device certificates presented over
  `usbmuxd` do not carry DNS SANs) and client session resumption disabled
  (`reuse_sessions: false` unless only TLS 1.3 is configured, and
  `session_tickets: :disabled` whenever TLS 1.3 is enabled). All `usbmuxd`
  device tunnels share the same local socket endpoint, so disabling client
  session resumption prevents OTP `:ssl` from reusing a cached session across
  connections and skipping peer certificate verification.

  Real iOS pair records issue `DeviceCertificate` with empty Distinguished Names
  (`issuer == subject`), which Erlang/OTP's `:public_key` classifies as
  `:selfsigned_peer` before checking `cacerts`. When `device_certificate` is
  present, differs from `root_certificate`, and has empty issuer/subject DNs —
  and `:verify_peer` is active with no caller verification-policy overrides and
  session resumption remaining disabled — a 4-arity `:verify_fun` pins the peer
  certificate by exact wire DER match against `device_certificate`.
  Conventional pair records with non-empty DNs remain on OTP's built-in
  verifier.

  Optional `opts` are merged on top of the defaults. Passing options that
  enable session resumption (`reuse_sessions: true` or `:save`,
  `reuse_session`, `session_tickets: :auto` or `:manual`, `use_ticket`)
  overrides the default (which allows OTP to skip peer verification on resumed
  sessions over a shared `usbmuxd` endpoint) and disables automatic empty-DN
  pinning so fresh handshakes fall back to OTP's built-in verifier. Explicitly
  passing `reuse_sessions: false` or `session_tickets: :disabled` preserves
  pinning.
  """
  @spec ssl_options(t() | map(), keyword()) :: {:ok, keyword()} | {:error, Error.t()}
  def ssl_options(pair_record, opts \\ [])

  def ssl_options(
        %__MODULE__{
          host_certificate: host_cert,
          host_private_key: {key_type, key_der} = host_key,
          root_certificate: root_cert,
          device_certificate: device_cert
        },
        opts
      )
      when is_binary(host_cert) and key_type in @private_key_types and is_binary(key_der) and
             is_binary(root_cert) and
             (is_nil(device_cert) or (is_binary(device_cert) and byte_size(device_cert) > 0)) and
             is_list(opts) do
    unless Keyword.keyword?(opts),
      do: raise(ArgumentError, "expected a keyword list of :ssl options")

    base_opts = [
      cert: host_cert,
      key: host_key,
      cacerts: [root_cert],
      verify: :verify_peer,
      server_name_indication: :disable
    ]

    merged =
      base_opts
      |> Keyword.merge(opts)
      |> maybe_put_reuse_sessions(opts)
      |> maybe_put_session_tickets(opts)
      |> maybe_put_pinned_verify_fun(opts, root_cert, device_cert)

    {:ok, merged}
  end

  def ssl_options(%__MODULE__{}, opts) when is_list(opts) do
    {:error, Error.new(:invalid_pair_record, :invalid_struct)}
  end

  def ssl_options(map, opts) when is_map(map) and is_list(opts) do
    with {:ok, record} <- from_map(map) do
      ssl_options(record, opts)
    end
  end

  def ssl_options(_invalid, opts) when is_list(opts) do
    {:error, Error.new(:invalid_pair_record, :invalid_credentials)}
  end

  # ---------------------------------------------------------------------------
  # Field extraction
  # ---------------------------------------------------------------------------

  defp fetch_string(map, field) do
    case Map.fetch(map, field) do
      {:ok, value} when is_binary(value) and byte_size(value) > 0 ->
        {:ok, value}

      {:ok, _invalid} ->
        {:error, Error.new(:invalid_pair_record, {:invalid_field, field})}

      :error ->
        {:error, Error.new(:invalid_pair_record, {:missing_field, field})}
    end
  end

  defp fetch_bytes(map, field) do
    case Map.fetch(map, field) do
      {:ok, %Pealist.Data{bytes: bytes}} when is_binary(bytes) and byte_size(bytes) > 0 ->
        {:ok, bytes}

      {:ok, bytes} when is_binary(bytes) and byte_size(bytes) > 0 ->
        {:ok, bytes}

      {:ok, _invalid} ->
        {:error, Error.new(:invalid_pair_record, {:invalid_field, field})}

      :error ->
        {:error, Error.new(:invalid_pair_record, {:missing_field, field})}
    end
  end

  # ---------------------------------------------------------------------------
  # PEM / DER decoding via :public_key
  # ---------------------------------------------------------------------------

  defp decode_certificate(bytes, field) do
    case safe_pem_decode(bytes) do
      {:ok, [{:Certificate, der, :not_encrypted}]} ->
        validate_certificate_der(der, field)

      {:ok, []} ->
        if pem_like?(bytes) do
          {:error, Error.new(:invalid_pair_record, {:invalid_certificate, field})}
        else
          validate_certificate_der(bytes, field)
        end

      {:ok, _unexpected_entries} ->
        {:error, Error.new(:invalid_pair_record, {:invalid_certificate, field})}

      :error ->
        {:error, Error.new(:invalid_pair_record, {:invalid_certificate, field})}
    end
  end

  defp validate_certificate_der(der, field) when is_binary(der) do
    _ = :public_key.pkix_decode_cert(der, :otp)
    {:ok, der}
  catch
    _, _ -> {:error, Error.new(:invalid_pair_record, {:invalid_certificate, field})}
  end

  defp decode_private_key(bytes, field) do
    case safe_pem_decode(bytes) do
      {:ok, [{type, der, :not_encrypted}]} when type in @private_key_types ->
        validate_private_key_der(type, der, field)

      {:ok, [{type, _der, cipher}]}
      when type in @private_key_types and cipher != :not_encrypted ->
        {:error, Error.new(:invalid_pair_record, {:encrypted_private_key, field})}

      {:ok, []} ->
        if pem_like?(bytes) do
          {:error, Error.new(:invalid_pair_record, {:invalid_private_key, field})}
        else
          decode_private_key_der(bytes, @private_key_types, field)
        end

      {:ok, [{type, _der, _cipher}]} ->
        single_entry_private_key_error(type, field)

      {:ok, _unexpected_entries} ->
        {:error, Error.new(:invalid_pair_record, {:invalid_private_key, field})}

      :error ->
        private_key_pem_error(bytes, field)
    end
  end

  defp single_entry_private_key_error(type, field) do
    reason =
      if encrypted_private_key_info?(type),
        do: :encrypted_private_key,
        else: :invalid_private_key

    {:error, Error.new(:invalid_pair_record, {reason, field})}
  end

  defp encrypted_private_key_info?(type) do
    # OTP's pem_decode/1 spec omits :EncryptedPrivateKeyInfo and the
    # {:no_asn1, :new_openssh} tuple returned for OpenSSH keys.
    Atom.to_string(type) == "EncryptedPrivateKeyInfo"
  rescue
    ArgumentError -> false
  end

  defp private_key_pem_error(bytes, field) do
    reason = if encrypted_pem?(bytes), do: :encrypted_private_key, else: :invalid_private_key
    {:error, Error.new(:invalid_pair_record, {reason, field})}
  end

  defp validate_private_key_der(type, der, field) when is_binary(der) do
    _ = :public_key.der_decode(type, der)
    {:ok, {type, der}}
  catch
    _, _ -> {:error, Error.new(:invalid_pair_record, {:invalid_private_key, field})}
  end

  defp decode_private_key_der(_der, [], field) do
    {:error, Error.new(:invalid_pair_record, {:invalid_private_key, field})}
  end

  defp decode_private_key_der(der, [type | rest], field) do
    case validate_private_key_der(type, der, field) do
      {:ok, key} -> {:ok, key}
      {:error, _} -> decode_private_key_der(der, rest, field)
    end
  end

  defp safe_pem_decode(bytes) when is_binary(bytes) do
    {:ok, :public_key.pem_decode(bytes)}
  catch
    _, _ -> :error
  end

  defp pem_like?(bytes) do
    :binary.match(bytes, "-----BEGIN ") != :nomatch
  end

  defp encrypted_pem?(bytes) do
    :binary.match(bytes, "-----BEGIN ENCRYPTED PRIVATE KEY-----") != :nomatch or
      :binary.match(bytes, "Proc-Type: 4,ENCRYPTED") != :nomatch
  end

  # ---------------------------------------------------------------------------
  # Peer certificate pinning (Apple empty-DN DeviceCertificate compatibility)
  # ---------------------------------------------------------------------------

  defp fetch_optional_certificate(map, field) do
    if Map.has_key?(map, field) do
      with {:ok, bytes} <- fetch_bytes(map, field) do
        decode_certificate(bytes, field)
      end
    else
      {:ok, nil}
    end
  end

  defp maybe_put_reuse_sessions(merged, opts) do
    if not Keyword.has_key?(opts, :reuse_sessions) and not tls13_only?(merged) do
      Keyword.put(merged, :reuse_sessions, false)
    else
      merged
    end
  end

  defp maybe_put_session_tickets(merged, opts) do
    if not Keyword.has_key?(opts, :session_tickets) and tls13_enabled?(merged) do
      Keyword.put(merged, :session_tickets, :disabled)
    else
      merged
    end
  end

  defp tls13_only?(merged) do
    versions = configured_versions(merged)
    is_list(versions) and versions != [] and Enum.all?(versions, &(&1 == :"tlsv1.3"))
  end

  defp tls13_enabled?(merged) do
    versions = configured_versions(merged)
    is_list(versions) and Enum.member?(versions, :"tlsv1.3")
  end

  defp configured_versions(merged) do
    case Keyword.get_values(merged, :versions) do
      [] ->
        default_supported_versions(last_opt(merged, :protocol, :tls))

      values ->
        List.last(values)
    end
  end

  defp default_supported_versions(:dtls), do: Keyword.get(:ssl.versions(), :supported_dtls, [])
  defp default_supported_versions(_protocol), do: Keyword.get(:ssl.versions(), :supported, [])

  defp maybe_put_pinned_verify_fun(merged, opts, root_cert, device_cert)
       when is_binary(device_cert) and device_cert != root_cert do
    if empty_dn_cert_der?(device_cert) and
         default_verification_policy?(merged, opts) and
         session_resumption_disabled?(merged) do
      Keyword.put(merged, :verify_fun, {&verify_pinned_device_cert/4, device_cert})
    else
      merged
    end
  end

  defp maybe_put_pinned_verify_fun(merged, _opts, _root_cert, _device_cert), do: merged

  defp default_verification_policy?(merged, opts) do
    last_opt(merged, :verify, :verify_peer) == :verify_peer and
      last_opt(merged, :server_name_indication, :disable) == :disable and
      last_opt(merged, :crl_check, false) == false and
      last_opt(merged, :stapling, :no_staple) in [:no_staple, false] and
      not Enum.any?(@pin_disabling_opts, &Keyword.has_key?(opts, &1))
  end

  defp session_resumption_disabled?(merged) do
    last_opt(merged, :reuse_sessions, false) == false and
      last_opt(merged, :session_tickets, :disabled) == :disabled
  end

  defp last_opt(keyword, key, default) do
    case Keyword.get_values(keyword, key) do
      [] -> default
      values -> List.last(values)
    end
  end

  defp empty_dn_cert_der?(cert_der) when is_binary(cert_der) do
    {:OTPCertificate, tbs, _sig_alg, _sig} = :public_key.pkix_decode_cert(cert_der, :otp)
    elem(tbs, 4) == @empty_dn and elem(tbs, 6) == @empty_dn
  catch
    _, _ -> false
  end

  defp verify_pinned_device_cert(_otp_cert, der_cert, {:bad_cert, :selfsigned_peer}, device_cert)
       when der_cert == device_cert do
    {:valid, device_cert}
  end

  defp verify_pinned_device_cert(_otp_cert, der_cert, :valid_peer, device_cert)
       when der_cert == device_cert do
    {:valid, device_cert}
  end

  defp verify_pinned_device_cert(_otp_cert, _der_cert, {:extension, _ext}, device_cert) do
    {:unknown, device_cert}
  end

  defp verify_pinned_device_cert(_otp_cert, _der_cert, {:bad_cert, _reason} = event, _device_cert) do
    {:fail, event}
  end

  defp verify_pinned_device_cert(_otp_cert, _der_cert, _event, _device_cert) do
    {:fail, {:bad_cert, :selfsigned_peer}}
  end
end
