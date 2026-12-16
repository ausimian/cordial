defmodule Cordial.Transport.Socket do
  @moduledoc """
  Layer 3 `Cordial.Transport` implementation over `:gen_tcp` and `:ssl`.

  Supports connecting to local Unix domain sockets (defaulting to
  `{:local, "/var/run/usbmuxd"}`) and TCP endpoints (`{:tcp, host, port}`),
  mid-stream TLS upgrade via `:ssl.connect/3`, and uniform socket operations
  and mailbox message normalization across plaintext and TLS connections.

  Both `connect/1` and `upgrade_tls/2` explicitly configure sockets in raw
  passive binary mode (`[:binary, active: false, packet: :raw]`) so OTP packet
  framing cannot interfere with `Cordial.Wire` codecs.
  """

  @behaviour Cordial.Transport

  use Cordial.Boundary,
    top_level?: true,
    deps: [Cordial.Error, Cordial.Transport, Cordial.Transport.PairRecord],
    exports: []

  alias Cordial.Error
  alias Cordial.Transport.PairRecord

  @default_endpoint {:local, "/var/run/usbmuxd"}
  @default_connect_timeout 5_000
  @default_tls_timeout 5_000
  @raw_passive_binary [:binary, active: false, packet: :raw, header: 0, deliver: :term]
  @sensitive_ssl_options [
    :key,
    :keyfile,
    :password,
    :certs_keys,
    :psk_identity,
    :srp_identity,
    :use_ticket,
    :user_lookup_fun
  ]

  @type mode :: :tcp | :ssl
  @type endpoint ::
          {:local, Path.t()}
          | {:tcp, String.t() | charlist() | :inet.ip_address(), 1..65_535}

  @type t :: %__MODULE__{
          mode: mode(),
          socket: :gen_tcp.socket() | :ssl.sslsocket()
        }

  @enforce_keys [:mode, :socket]
  defstruct [:mode, :socket]

  @doc """
  Returns the default `usbmuxd` endpoint (`{:local, "/var/run/usbmuxd"}`).
  """
  @spec default_endpoint() :: {:local, String.t()}
  def default_endpoint, do: @default_endpoint

  @doc """
  Returns `true` if `socket` has been upgraded to TLS.
  """
  @spec tls?(t()) :: boolean()
  def tls?(%__MODULE__{mode: :ssl}), do: true
  def tls?(%__MODULE__{mode: :tcp}), do: false

  # ---------------------------------------------------------------------------
  # Cordial.Transport callbacks
  # ---------------------------------------------------------------------------

  @impl Cordial.Transport
  @spec connect(endpoint()) :: {:ok, t()} | {:error, Error.t()}
  def connect(endpoint \\ @default_endpoint) do
    connect(endpoint, [])
  end

  @doc """
  Opens a raw passive binary `:gen_tcp` connection to `endpoint`.

  ## Options

    * `:timeout` — connect timeout in milliseconds or `:infinity` (default `5_000`).
  """
  @spec connect(endpoint(), keyword()) :: {:ok, t()} | {:error, Error.t()}
  def connect(endpoint, opts) when is_list(opts) do
    with {:ok, timeout} <- extract_connect_timeout(opts),
         {:ok, target} <- normalize_endpoint(endpoint) do
      case do_connect(target, timeout) do
        {:ok, tcp_sock} -> {:ok, %__MODULE__{mode: :tcp, socket: tcp_sock}}
        {:error, reason} -> {:error, normalize_error(reason)}
      end
    end
  end

  def connect(_endpoint, opts) do
    {:error, Error.new(:invalid_option, opts)}
  end

  @impl Cordial.Transport
  @spec send(t(), iodata()) :: :ok | {:error, Error.t()}
  def send(%__MODULE__{mode: :tcp, socket: sock}, payload)
      when is_binary(payload) or is_list(payload) do
    safe_send(fn -> :gen_tcp.send(sock, payload) end)
  end

  def send(%__MODULE__{mode: :ssl, socket: sock}, payload)
      when is_binary(payload) or is_list(payload) do
    safe_send(fn -> :ssl.send(sock, payload) end)
  end

  def send(%__MODULE__{}, _payload) do
    {:error, Error.new(:transport_error, :einval)}
  end

  def send(_invalid, _payload) do
    {:error, Error.new(:transport_error, :invalid_socket)}
  end

  @impl Cordial.Transport
  @spec recv(t(), non_neg_integer(), timeout()) :: {:ok, binary()} | {:error, Error.t()}
  def recv(socket, length, timeout \\ :infinity)

  def recv(%__MODULE__{mode: :tcp, socket: sock}, length, timeout)
      when is_integer(length) and length >= 0 and
             (timeout == :infinity or (is_integer(timeout) and timeout >= 0)) do
    case :gen_tcp.recv(sock, length, timeout) do
      {:ok, data} -> {:ok, data}
      {:error, reason} -> {:error, normalize_error(reason)}
    end
  end

  def recv(%__MODULE__{mode: :ssl, socket: sock}, length, timeout)
      when is_integer(length) and length >= 0 and
             (timeout == :infinity or (is_integer(timeout) and timeout >= 0)) do
    case :ssl.recv(sock, length, timeout) do
      {:ok, data} -> {:ok, data}
      {:error, reason} -> {:error, normalize_error(reason)}
    end
  end

  def recv(%__MODULE__{}, _length, _timeout) do
    {:error, Error.new(:transport_error, :einval)}
  end

  def recv(_invalid, _length, _timeout) do
    {:error, Error.new(:transport_error, :invalid_socket)}
  end

  @impl Cordial.Transport
  @spec setopts(t(), keyword()) :: :ok | {:error, Error.t()}
  def setopts(%__MODULE__{mode: mode, socket: sock}, opts) when is_list(opts) do
    with :ok <- validate_setopts(opts) do
      result =
        case mode do
          :tcp -> :inet.setopts(sock, opts)
          :ssl -> :ssl.setopts(sock, opts)
        end

      case result do
        :ok -> :ok
        {:error, reason} -> {:error, normalize_error(reason)}
      end
    end
  end

  def setopts(%__MODULE__{}, opts) do
    {:error, Error.new(:invalid_option, opts)}
  end

  def setopts(_invalid, _opts) do
    {:error, Error.new(:transport_error, :invalid_socket)}
  end

  @impl Cordial.Transport
  @spec controlling_process(t(), pid()) :: :ok | {:error, Error.t()}
  def controlling_process(%__MODULE__{mode: :tcp, socket: sock}, pid) when is_pid(pid) do
    case :gen_tcp.controlling_process(sock, pid) do
      :ok -> :ok
      {:error, reason} -> {:error, normalize_error(reason)}
    end
  end

  def controlling_process(%__MODULE__{mode: :ssl, socket: sock}, pid) when is_pid(pid) do
    case :ssl.controlling_process(sock, pid) do
      :ok -> :ok
      {:error, reason} -> {:error, normalize_error(reason)}
    end
  end

  def controlling_process(%__MODULE__{}, _pid) do
    {:error, Error.new(:transport_error, :einval)}
  end

  def controlling_process(_invalid, _pid) do
    {:error, Error.new(:transport_error, :invalid_socket)}
  end

  @impl Cordial.Transport
  @spec upgrade_tls(t(), Cordial.Transport.credentials()) :: {:ok, t()} | {:error, Error.t()}
  def upgrade_tls(socket, credentials) do
    upgrade_tls(socket, credentials, @default_tls_timeout)
  end

  @doc """
  Upgrades a plaintext TCP/Unix socket to TLS using `:ssl.connect/3` with an
  explicit handshake `timeout`.

  Accepts a `%Cordial.Transport.PairRecord{}`, a raw `usbmuxd` pair record map,
  or prepared `:ssl` client options. Always enforces raw passive binary mode
  (`[:binary, active: false, packet: :raw]`) on both the underlying TCP socket
  before handshaking and the resulting `:ssl` socket.
  """
  @spec upgrade_tls(t(), Cordial.Transport.credentials(), timeout()) ::
          {:ok, t()} | {:error, Error.t()}
  def upgrade_tls(%__MODULE__{mode: :tcp, socket: tcp_sock}, credentials, timeout)
      when timeout == :infinity or (is_integer(timeout) and timeout >= 0) do
    with {:ok, raw_ssl_opts} <- prepare_ssl_options(credentials),
         :ok <- ensure_raw_passive_binary(tcp_sock) do
      ssl_opts = enforce_raw_passive_binary(raw_ssl_opts)

      try do
        case :ssl.connect(tcp_sock, ssl_opts, timeout) do
          {:ok, ssl_sock} -> {:ok, %__MODULE__{mode: :ssl, socket: ssl_sock}}
          {:error, reason} -> {:error, Error.new(:tls_failed, sanitize_tls_error(reason))}
        end
      catch
        :error, _reason -> {:error, Error.new(:tls_failed, :invalid_ssl_options)}
        :exit, {:timeout, _} -> {:error, Error.new(:tls_failed, :timeout)}
        :exit, _reason -> {:error, Error.new(:tls_failed, :invalid_ssl_options)}
      end
    end
  end

  def upgrade_tls(%__MODULE__{mode: :ssl}, _credentials, _timeout) do
    {:error, Error.new(:tls_failed, :already_tls)}
  end

  def upgrade_tls(%__MODULE__{}, _credentials, timeout) do
    {:error, Error.new(:invalid_option, {:timeout, timeout})}
  end

  def upgrade_tls(_invalid, _credentials, _timeout) do
    {:error, Error.new(:transport_error, :invalid_socket)}
  end

  @impl Cordial.Transport
  @spec close(t()) :: :ok
  def close(%__MODULE__{mode: :tcp, socket: sock}) do
    _ = :gen_tcp.close(sock)
    :ok
  end

  def close(%__MODULE__{mode: :ssl, socket: sock}) do
    _ = :ssl.close(sock)
    :ok
  end

  def close(_invalid), do: :ok

  @impl Cordial.Transport
  @spec handle_msg(term(), t()) ::
          {:data, binary()} | :closed | {:error, Error.t()} | :ignore
  def handle_msg({:tcp, sock, data}, %__MODULE__{mode: :tcp, socket: sock})
      when is_binary(data) do
    {:data, data}
  end

  def handle_msg({:tcp_closed, sock}, %__MODULE__{mode: :tcp, socket: sock}) do
    :closed
  end

  def handle_msg({:tcp_error, sock, reason}, %__MODULE__{mode: :tcp, socket: sock}) do
    {:error, normalize_error(reason)}
  end

  def handle_msg({:ssl, sock, data}, %__MODULE__{mode: :ssl, socket: sock})
      when is_binary(data) do
    {:data, data}
  end

  def handle_msg({:ssl_closed, sock}, %__MODULE__{mode: :ssl, socket: sock}) do
    :closed
  end

  def handle_msg({:ssl_error, sock, reason}, %__MODULE__{mode: :ssl, socket: sock}) do
    {:error, normalize_error(reason)}
  end

  def handle_msg(_msg, _socket) do
    :ignore
  end

  # ---------------------------------------------------------------------------
  # Helpers
  # ---------------------------------------------------------------------------

  defp extract_connect_timeout(opts) do
    if Keyword.keyword?(opts) do
      case Keyword.keys(opts) -- [:timeout] do
        [] ->
          timeout = Keyword.get(opts, :timeout, @default_connect_timeout)

          if timeout == :infinity or (is_integer(timeout) and timeout >= 0) do
            {:ok, timeout}
          else
            {:error, Error.new(:invalid_option, {:timeout, timeout})}
          end

        [unknown | _] ->
          {:error, Error.new(:invalid_option, {unknown, Keyword.fetch!(opts, unknown)})}
      end
    else
      {:error, Error.new(:invalid_option, opts)}
    end
  end

  defp normalize_endpoint({:local, path}) when is_binary(path) and byte_size(path) > 0 do
    if :binary.match(path, <<0>>) == :nomatch do
      {:ok, {:local, path}}
    else
      {:error, Error.new(:transport_error, {:invalid_endpoint, {:local, path}})}
    end
  end

  defp normalize_endpoint({:tcp, host, port})
       when is_integer(port) and port >= 1 and port <= 65_535 do
    case normalize_tcp_host(host) do
      {:ok, normalized_host} ->
        {:ok, {:tcp, normalized_host, port}}

      :error ->
        {:error, Error.new(:transport_error, {:invalid_endpoint, {:tcp, host, port}})}
    end
  end

  defp normalize_endpoint(endpoint) do
    {:error, Error.new(:transport_error, {:invalid_endpoint, endpoint})}
  end

  defp normalize_tcp_host(host) when is_binary(host) and byte_size(host) > 0 do
    if String.valid?(host) and :binary.match(host, <<0>>) == :nomatch do
      {:ok, parse_host_charlist(String.to_charlist(host))}
    else
      :error
    end
  end

  defp normalize_tcp_host(host) when is_list(host) and host != [] do
    if valid_host_charlist?(host), do: {:ok, parse_host_charlist(host)}, else: :error
  end

  defp normalize_tcp_host(host) when is_tuple(host) do
    if :inet.is_ip_address(host), do: {:ok, host}, else: :error
  end

  defp normalize_tcp_host(_host), do: :error

  defp parse_host_charlist(charlist) do
    case :inet.parse_address(charlist) do
      {:ok, ip_tuple} -> ip_tuple
      {:error, :einval} -> charlist
    end
  end

  defp valid_host_charlist?([]), do: true

  defp valid_host_charlist?([ch | rest]) when is_integer(ch) and ch >= 1 and ch <= 255 do
    valid_host_charlist?(rest)
  end

  defp valid_host_charlist?(_other), do: false

  defp do_connect({:local, path}, timeout) do
    safe_connect(fn ->
      :gen_tcp.connect({:local, path}, 0, @raw_passive_binary, timeout)
    end)
  end

  defp do_connect({:tcp, host, port}, timeout) when is_tuple(host) do
    connect_tcp(host, port, @raw_passive_binary ++ [nodelay: true], timeout)
  end

  defp do_connect({:tcp, host, port}, timeout) when is_list(host) do
    opts = @raw_passive_binary ++ [nodelay: true]

    case hostname_families() do
      [primary, fallback] ->
        connect_hostname(host, port, opts, primary, fallback, timeout)

      :custom ->
        connect_tcp(host, port, opts, timeout)
    end
  end

  defp hostname_families do
    case :inet_db.tcp_module() do
      :inet_tcp -> [:inet, :inet6]
      :inet6_tcp -> [:inet6, :inet]
      _custom -> :custom
    end
  end

  defp connect_hostname(host, port, opts, primary, _fallback, 0) do
    connect_tcp(host, port, [primary | opts], 0)
  end

  defp connect_hostname(host, port, opts, primary, fallback, timeout) do
    deadline = connect_deadline(timeout)

    case connect_tcp(host, port, [primary | opts], timeout) do
      {:ok, _sock} = ok ->
        ok

      {:error, reason} when reason in [:timeout, :einval] ->
        {:error, reason}

      {:error, primary_reason} ->
        case remaining_timeout(deadline) do
          :expired ->
            {:error, :timeout}

          remaining ->
            case connect_tcp(host, port, [fallback | opts], remaining) do
              {:ok, _sock} = ok ->
                ok

              {:error, fallback_reason} ->
                {:error, select_connect_error(primary_reason, fallback_reason)}
            end
        end
    end
  end

  defp connect_tcp(host, port, opts, timeout) do
    safe_connect(fn ->
      :gen_tcp.connect(host, port, opts, timeout)
    end)
  end

  defp connect_deadline(:infinity), do: :infinity
  defp connect_deadline(timeout), do: System.monotonic_time(:microsecond) + timeout * 1_000

  defp remaining_timeout(:infinity), do: :infinity

  defp remaining_timeout(deadline) do
    remaining_us = deadline - System.monotonic_time(:microsecond)
    if remaining_us > 0, do: div(remaining_us + 999, 1_000), else: :expired
  end

  defp select_connect_error(primary_reason, fallback_reason) do
    if connect_error_priority(fallback_reason) >= connect_error_priority(primary_reason) do
      fallback_reason
    else
      primary_reason
    end
  end

  defp connect_error_priority(reason)
       when reason in [:eafnosupport, :eprotonosupport, :eaddrnotavail],
       do: 0

  defp connect_error_priority(reason)
       when reason in [:nxdomain, :enoent, :try_again, :servfail],
       do: 1

  defp connect_error_priority(reason)
       when reason in [:enetunreach, :ehostunreach, :enetdown, :ehostdown],
       do: 2

  defp connect_error_priority(_reason), do: 3

  defp safe_connect(fun) do
    try do
      fun.()
    catch
      :exit, :badarg -> {:error, :einval}
      :error, :badarg -> {:error, :einval}
    end
  end

  defp safe_send(fun) do
    try do
      case fun.() do
        :ok -> :ok
        {:error, reason} -> {:error, normalize_error(reason)}
      end
    catch
      :exit, :badarg -> {:error, Error.new(:transport_error, :einval)}
      :error, :badarg -> {:error, Error.new(:transport_error, :einval)}
    end
  end

  defp validate_setopts([]), do: :ok

  defp validate_setopts([{:active, mode} | rest]) when mode in [false, :once, true] do
    validate_setopts(rest)
  end

  defp validate_setopts([{:active, invalid} | _rest]) do
    {:error, Error.new(:invalid_option, {:active, invalid})}
  end

  defp validate_setopts([:list | _rest]) do
    {:error, Error.new(:invalid_option, :list)}
  end

  defp validate_setopts([{:mode, :binary} | rest]) do
    validate_setopts(rest)
  end

  defp validate_setopts([{:mode, invalid} | _rest]) do
    {:error, Error.new(:invalid_option, {:mode, invalid})}
  end

  defp validate_setopts([{:packet, :raw} | rest]) do
    validate_setopts(rest)
  end

  defp validate_setopts([{:packet, invalid} | _rest]) do
    {:error, Error.new(:invalid_option, {:packet, invalid})}
  end

  defp validate_setopts([{:header, 0} | rest]) do
    validate_setopts(rest)
  end

  defp validate_setopts([{:header, invalid} | _rest]) do
    {:error, Error.new(:invalid_option, {:header, invalid})}
  end

  defp validate_setopts([{:deliver, :term} | rest]) do
    validate_setopts(rest)
  end

  defp validate_setopts([{:deliver, invalid} | _rest]) do
    {:error, Error.new(:invalid_option, {:deliver, invalid})}
  end

  defp validate_setopts([:binary | rest]) do
    validate_setopts(rest)
  end

  defp validate_setopts([{key, _val} | rest]) when is_atom(key) do
    validate_setopts(rest)
  end

  defp validate_setopts([invalid | _rest]) do
    {:error, Error.new(:invalid_option, invalid)}
  end

  defp validate_setopts(improper_tail) do
    {:error, Error.new(:invalid_option, improper_tail)}
  end

  defp prepare_ssl_options(%PairRecord{} = record) do
    PairRecord.ssl_options(record)
  end

  defp prepare_ssl_options(map) when is_map(map) do
    PairRecord.ssl_options(map)
  end

  defp prepare_ssl_options(opts) when is_list(opts) do
    case validate_ssl_option_list(opts, 0) do
      :ok -> {:ok, opts}
      {:error, _} = err -> err
    end
  end

  defp prepare_ssl_options(_invalid) do
    {:error, Error.new(:tls_failed, :invalid_credentials)}
  end

  defp validate_ssl_option_list([], _idx), do: :ok

  defp validate_ssl_option_list([{:handshake, :full} | rest], idx) do
    validate_ssl_option_list(rest, idx + 1)
  end

  defp validate_ssl_option_list([{:handshake, _mode} | _rest], _idx) do
    {:error, Error.new(:tls_failed, {:unsupported_option, :handshake})}
  end

  defp validate_ssl_option_list([{key, _value} | rest], idx) when is_atom(key) do
    validate_ssl_option_list(rest, idx + 1)
  end

  defp validate_ssl_option_list([flag | rest], idx) when is_atom(flag) do
    validate_ssl_option_list(rest, idx + 1)
  end

  defp validate_ssl_option_list([_invalid | _rest], idx) do
    {:error, Error.new(:tls_failed, {:invalid_ssl_option, idx})}
  end

  defp validate_ssl_option_list(_improper_tail, idx) do
    {:error, Error.new(:tls_failed, {:invalid_ssl_option, idx})}
  end

  defp ensure_raw_passive_binary(tcp_sock) do
    case :inet.setopts(tcp_sock, @raw_passive_binary) do
      :ok -> :ok
      {:error, reason} -> {:error, Error.new(:tls_failed, reason)}
    end
  end

  defp enforce_raw_passive_binary(ssl_opts) do
    filtered =
      Enum.reject(ssl_opts, fn
        :binary -> true
        :list -> true
        {:mode, _} -> true
        {:active, _} -> true
        {:packet, _} -> true
        {:header, _} -> true
        {:deliver, _} -> true
        _other -> false
      end)

    @raw_passive_binary ++ filtered
  end

  defp sanitize_tls_error({:options, detail}) do
    {:options, redact_ssl_term(detail)}
  end

  defp sanitize_tls_error({:options, kind, detail}) do
    {:options, kind, redact_ssl_term(detail)}
  end

  defp sanitize_tls_error(reason), do: reason

  defp redact_ssl_term({key, _val}) when key in @sensitive_ssl_options do
    {key, :redacted}
  end

  defp redact_ssl_term(tuple) when is_tuple(tuple) do
    tuple
    |> Tuple.to_list()
    |> Enum.map(&redact_ssl_term/1)
    |> List.to_tuple()
  end

  defp redact_ssl_term(map) when is_map(map) do
    Map.new(map, fn
      {key, _val} when key in @sensitive_ssl_options -> {key, :redacted}
      {key, val} -> {key, redact_ssl_term(val)}
    end)
  end

  defp redact_ssl_term(list) when is_list(list) do
    redact_ssl_list(list)
  end

  defp redact_ssl_term(other), do: other

  defp redact_ssl_list([]), do: []
  defp redact_ssl_list([h | t]), do: [redact_ssl_term(h) | redact_ssl_list(t)]
  defp redact_ssl_list(improper_tail), do: redact_ssl_term(improper_tail)

  defp normalize_error(:closed), do: Error.new(:closed)
  defp normalize_error(:timeout), do: Error.new(:timeout)
  defp normalize_error(%Error{} = err), do: err
  defp normalize_error(reason), do: Error.new(:transport_error, reason)
end
