defmodule Cordial.Transport.Socket do
  @moduledoc """
  Layer 3 `Cordial.Transport` implementation over `:gen_tcp` and `:ssl`.

  Supports connecting to local Unix domain sockets (defaulting to
  `{:local, "/var/run/usbmuxd"}`) and TCP endpoints (`{:tcp, host, port}`),
  mid-stream TLS upgrade via `:ssl.connect/3`, and uniform socket operations
  and mailbox message normalization across plaintext and TLS connections.

  Both `connect/2` and `upgrade_tls/3` explicitly configure sockets in raw
  passive binary mode (`[:binary, active: false, packet: :raw]`) so OTP packet
  framing cannot interfere with `Cordial.Wire` codecs.

  Runtime failures (refused or closed connections, timeouts, TLS failures) are
  returned as `{:error, %Cordial.Error{}}`. Programming errors (malformed
  endpoints, options, or arguments, or a handle that is not a socket) raise.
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
  @tls_close_timeout Cordial.Transport.default_close_timeout()
  @send_chunk_size 65_536
  @send_opt_keys [:send_timeout, :send_timeout_close]
  @raw_passive_binary [:binary, active: false, packet: :raw, header: 0, deliver: :term]
  @framing_opts [:mode, :packet, :header, :deliver]
  @sensitive_ssl_options [
    :key,
    :keyfile,
    :password,
    :certs_keys,
    :psk_identity,
    :srp_identity,
    :reuse_session,
    :use_ticket,
    :user_lookup_fun
  ]

  @type mode :: :tcp | :ssl
  @type endpoint ::
          {:local, Path.t()}
          | {:tcp, String.t() | charlist() | :inet.ip_address(), 1..65_535}

  @type t :: %__MODULE__{
          mode: mode(),
          socket: :gen_tcp.socket() | :ssl.sslsocket(),
          transport_socket: :gen_tcp.socket() | nil
        }

  @enforce_keys [:mode, :socket]
  defstruct [:mode, :socket, transport_socket: nil]

  defguardp is_timeout(timeout)
            when timeout == :infinity or (is_integer(timeout) and timeout >= 0)

  @doc """
  Returns the default `usbmuxd` endpoint (`{:local, "/var/run/usbmuxd"}`).
  """
  @spec default_endpoint() :: {:local, String.t()}
  def default_endpoint, do: @default_endpoint

  @doc """
  Returns `true` if `socket` has been upgraded to TLS.
  """
  @spec tls?(t()) :: boolean()
  def tls?(%__MODULE__{mode: mode}), do: mode == :ssl

  # ---------------------------------------------------------------------------
  # Cordial.Transport callbacks
  # ---------------------------------------------------------------------------

  @doc """
  Opens a raw passive binary `:gen_tcp` connection to `endpoint` within
  `timeout` milliseconds (or `:infinity`, default `5_000`).

  Hostnames are resolved using the VM's default address family; IP address
  literals (strings, charlists, or tuples) connect over their own family.
  """
  @impl Cordial.Transport
  @spec connect(endpoint(), timeout()) :: {:ok, t()} | {:error, Error.t()}
  def connect(endpoint \\ @default_endpoint, timeout \\ @default_connect_timeout) do
    if not is_timeout(timeout) do
      raise ArgumentError, "invalid timeout: #{inspect(timeout)}"
    end

    case do_connect(normalize_endpoint!(endpoint), timeout) do
      {:ok, tcp_sock} -> {:ok, %__MODULE__{mode: :tcp, socket: tcp_sock}}
      {:error, reason} -> {:error, Error.from_reason(reason)}
    end
  end

  @doc """
  Sends `payload` over `socket` within `timeout` (default `:infinity`).

  With `:infinity` the caller sets no deadline, and the write runs under the
  socket's own `:send_timeout` and `:send_timeout_close` options (unbounded
  unless configured with `setopts/2`).

  A finite `timeout` is an overall deadline: payloads are written in 64 KiB
  chunks, each bounded by the remaining budget via `:send_timeout`, and bytes
  still queued in the TCP port afterwards must drain before the deadline.

  If a finite-timeout send fails or times out, `socket` is closed abortively
  (discarding queued bytes) so a partially written payload cannot
  desynchronize later operations. Otherwise the socket's prior
  `:send_timeout` and `:send_timeout_close` options are restored.
  """
  @impl Cordial.Transport
  @spec send(t(), iodata(), timeout()) :: :ok | {:error, Error.t()}
  def send(socket, payload, timeout \\ :infinity)

  def send(%__MODULE__{} = socket, payload, :infinity)
      when is_binary(payload) or is_list(payload) do
    raw_send(socket, payload)
  end

  def send(%__MODULE__{} = socket, payload, timeout)
      when (is_binary(payload) or is_list(payload)) and is_timeout(timeout) do
    with {:ok, saved_opts} <- get_send_opts(socket) do
      try do
        timed_send(socket, payload, timeout)
      after
        if not closed?(socket), do: set_send_opts(socket, saved_opts)
      end
    end
  end

  @impl Cordial.Transport
  @spec recv(t(), non_neg_integer(), timeout()) :: {:ok, binary()} | {:error, Error.t()}
  def recv(%__MODULE__{mode: mode, socket: sock}, length, timeout \\ :infinity)
      when is_integer(length) and length >= 0 and is_timeout(timeout) do
    case socket_module(mode).recv(sock, length, timeout) do
      {:ok, data} -> {:ok, data}
      {:error, reason} -> {:error, Error.from_reason(reason)}
    end
  end

  @doc """
  Applies socket options. Options that would break the raw passive binary
  framing Cordial relies on (list mode, OTP packet framing, `:header`,
  non-`:term` delivery, or integer `:active` counts) raise `ArgumentError`.
  """
  @impl Cordial.Transport
  @spec setopts(t(), keyword()) :: :ok | {:error, Error.t()}
  def setopts(%__MODULE__{mode: mode, socket: sock}, opts) when is_list(opts) do
    Enum.each(opts, &validate_setopt!/1)

    case options_module(mode).setopts(sock, opts) do
      :ok -> :ok
      {:error, reason} -> {:error, Error.from_reason(reason)}
    end
  end

  @impl Cordial.Transport
  @spec controlling_process(t(), pid()) :: :ok | {:error, Error.t()}
  def controlling_process(%__MODULE__{mode: mode, socket: sock}, pid) when is_pid(pid) do
    case socket_module(mode).controlling_process(sock, pid) do
      :ok -> :ok
      {:error, reason} -> {:error, Error.from_reason(reason)}
    end
  end

  @doc """
  Upgrades a plaintext TCP/Unix socket to TLS using `:ssl.connect/3`, bounding
  credential preparation, socket setup, and the handshake by `timeout` (default
  `5_000`). If setup exhausts the budget, returns
  `{:error, %Cordial.Error{reason: :tls_failed, detail: :timeout}}` without
  starting the handshake or closing the socket.

  Accepts a `%Cordial.Transport.PairRecord{}`, a raw `usbmuxd` pair record map,
  or prepared `:ssl` client options. Always enforces raw passive binary mode
  (`[:binary, active: false, packet: :raw]`) on both the underlying TCP socket
  before handshaking and the resulting `:ssl` socket.

  For prepared `:ssl` option lists, defaults `reuse_sessions: false` whenever
  pre-TLS 1.3 versions can be negotiated and `:reuse_sessions` is not explicitly
  specified. This prevents OTP `:ssl` from resuming cached TLS 1.2 sessions
  across connections sharing a `usbmuxd` endpoint and skipping peer
  verification. Callers configuring only TLS 1.3 (`versions: [:"tlsv1.3"]`) do
  not receive `reuse_sessions: false` (which OTP `:ssl` rejects), and any
  explicit `:reuse_sessions` option is preserved.

  Malformed `:ssl` options raise `ArgumentError` without including option
  values, and option errors returned by `:ssl` have sensitive values (keys,
  passwords, identities, tickets) redacted.
  """
  @impl Cordial.Transport
  @spec upgrade_tls(t(), Cordial.Transport.credentials(), timeout()) ::
          {:ok, t()} | {:error, Error.t()}
  def upgrade_tls(socket, credentials, timeout \\ @default_tls_timeout)

  def upgrade_tls(%__MODULE__{mode: :tcp, socket: tcp_sock}, credentials, timeout)
      when is_timeout(timeout) do
    deadline = new_deadline(timeout)

    with {:ok, ssl_opts} <- prepare_ssl_options(credentials),
         {:ok, _remaining} <- remaining_budget(deadline),
         :ok <- ensure_raw_passive_binary(tcp_sock),
         ssl_opts = enforce_raw_passive_binary(ssl_opts),
         {:ok, remaining} <- remaining_budget(deadline) do
      case ssl_connect(tcp_sock, ssl_opts, remaining) do
        {:ok, ssl_sock} ->
          {:ok, %__MODULE__{mode: :ssl, socket: ssl_sock, transport_socket: tcp_sock}}

        {:error, reason} ->
          {:error, Error.new(:tls_failed, sanitize_tls_error(reason))}
      end
    end
  end

  @impl Cordial.Transport
  @spec close(t()) :: :ok
  @spec close(t(), timeout()) :: :ok
  def close(socket, timeout \\ @tls_close_timeout)

  def close(%__MODULE__{mode: :tcp, socket: sock}, timeout) when is_timeout(timeout) do
    _ = :gen_tcp.close(sock)
    :ok
  end

  def close(%__MODULE__{mode: :ssl, socket: sock, transport_socket: tcp}, timeout)
      when is_timeout(timeout) do
    close_tls(sock, tcp, min(timeout, @tls_close_timeout))
    :ok
  end

  # OTP 28.3 ignores the timeout in :ssl.close/2 on established connections
  # and reads from TCP for up to five seconds after sending close_notify.
  # Interrupt the read at the deadline. With no time left the peer may
  # see EOF before it receives close_notify.
  defp close_tls(sock, tcp, 0) do
    _ = :gen_tcp.shutdown(tcp, :read)
    :ssl.close(sock, 0)
  end

  defp close_tls(sock, tcp, timeout) do
    {:ok, timer} = :timer.apply_after(timeout, :gen_tcp, :shutdown, [tcp, :read])

    try do
      :ssl.close(sock, timeout)
    after
      :timer.cancel(timer)
    end
  end

  @impl Cordial.Transport
  @spec handle_msg(term(), t()) ::
          {:data, binary()} | :closed | {:error, Error.t()} | :ignore
  def handle_msg({mode, sock, data}, %__MODULE__{mode: mode, socket: sock})
      when is_binary(data) do
    {:data, data}
  end

  def handle_msg({tag, sock}, %__MODULE__{mode: mode, socket: sock})
      when {mode, tag} in [{:tcp, :tcp_closed}, {:ssl, :ssl_closed}] do
    :closed
  end

  def handle_msg({tag, sock, reason}, %__MODULE__{mode: mode, socket: sock})
      when {mode, tag} in [{:tcp, :tcp_error}, {:ssl, :ssl_error}] do
    {:error, Error.from_reason(reason)}
  end

  def handle_msg(_msg, %__MODULE__{}), do: :ignore

  @doc false
  # Parses a `{:tcp, host, port}` endpoint host (binary, charlist, or IP tuple)
  # into an IP address tuple or a hostname charlist for `:gen_tcp.connect/4`.
  @spec parse_host(term()) :: {:ok, :inet.ip_address() | charlist()} | :error
  def parse_host(host) when is_binary(host) and byte_size(host) > 0 do
    if String.valid?(host) and :binary.match(host, <<0>>) == :nomatch do
      {:ok, parse_host_charlist(String.to_charlist(host))}
    else
      :error
    end
  end

  def parse_host(host) when is_list(host) and host != [] do
    if valid_host_charlist?(host), do: {:ok, parse_host_charlist(host)}, else: :error
  end

  def parse_host(host) when is_tuple(host) do
    if :inet.is_ip_address(host), do: {:ok, host}, else: :error
  end

  def parse_host(_host), do: :error

  # ---------------------------------------------------------------------------
  # Connect
  # ---------------------------------------------------------------------------

  @doc false
  def normalize_endpoint!({:local, path} = endpoint) when is_binary(path) and path != "" do
    endpoint
  end

  def normalize_endpoint!({:tcp, host, port})
      when is_integer(port) and port in 1..65_535 do
    case parse_host(host) do
      {:ok, parsed} -> {:tcp, parsed, port}
      :error -> raise ArgumentError, "invalid endpoint"
    end
  end

  def normalize_endpoint!(_endpoint) do
    raise ArgumentError, "invalid endpoint"
  end

  defp parse_host_charlist(charlist) do
    case :inet.parse_address(charlist) do
      {:ok, ip_tuple} -> ip_tuple
      {:error, :einval} -> charlist
    end
  end

  defp valid_host_charlist?([]), do: true
  defp valid_host_charlist?([ch | rest]) when ch in 1..255, do: valid_host_charlist?(rest)
  defp valid_host_charlist?(_improper), do: false

  defp do_connect({:local, _path} = endpoint, timeout) do
    :gen_tcp.connect(endpoint, 0, @raw_passive_binary, timeout)
  catch
    # e.g. a path longer than the platform's `sun_path` limit
    :exit, :badarg -> raise ArgumentError, "invalid endpoint"
  end

  defp do_connect({:tcp, host, port}, timeout) do
    :gen_tcp.connect(host, port, [{:nodelay, true} | @raw_passive_binary], timeout)
  end

  # ---------------------------------------------------------------------------
  # Timed send
  # ---------------------------------------------------------------------------

  # Test-only clock override so deadline-expiry paths can be exercised
  # deterministically without sleeps. Reads are confined to the calling
  # process and fail open to the monotonic clock for any non-integer result.
  @doc false
  @spec put_clock((-> integer())) :: :ok
  def put_clock(clock_fun) when is_function(clock_fun, 0) do
    Process.put({__MODULE__, :clock}, clock_fun)
    :ok
  end

  @doc false
  @spec clear_clock() :: :ok
  def clear_clock do
    Process.delete({__MODULE__, :clock})
    :ok
  end

  defp timed_send(socket, payload, timeout) do
    deadline = new_deadline(timeout)

    case send_chunks(socket, IO.iodata_to_binary(payload), deadline, true) do
      :ok ->
        :ok

      {:error, _} = err ->
        :ok = abort_close(socket)
        err
    end
  end

  # The first chunk is always attempted (with a zero `:send_timeout` once the
  # budget is spent, so it only succeeds if it can be queued immediately);
  # later chunks fail fast once the deadline has passed.
  defp send_chunks(socket, data, deadline, first?) do
    {chunk, rest} = split_chunk(data)

    with {:ok, timeout} <- chunk_timeout(deadline, first?),
         :ok <- set_send_opts(socket, send_timeout: timeout, send_timeout_close: true),
         :ok <- raw_send(socket, chunk) do
      if rest == <<>> do
        flush_queued(socket, deadline)
      else
        send_chunks(socket, rest, deadline, false)
      end
    end
  end

  defp split_chunk(data) when byte_size(data) <= @send_chunk_size, do: {data, <<>>}

  defp split_chunk(data) do
    <<chunk::binary-size(@send_chunk_size), rest::binary>> = data
    {chunk, rest}
  end

  defp chunk_timeout(deadline, first?) do
    case remaining_ms(deadline) do
      0 when not first? -> {:error, Error.new(:timeout)}
      remaining -> {:ok, remaining}
    end
  end

  # `:gen_tcp.send/2` returns once bytes are queued in the port, so wait for a
  # non-empty port queue to drain (an empty send blocks while the port is
  # busy) within the remaining budget.
  defp flush_queued(%__MODULE__{mode: :tcp, socket: sock} = socket, deadline) do
    if port_queue_size(sock) > 0 do
      with :ok <- set_send_opts(socket, send_timeout: remaining_ms(deadline)) do
        raw_send(socket, <<>>)
      end
    else
      :ok
    end
  end

  defp flush_queued(%__MODULE__{mode: :ssl}, _deadline), do: :ok

  defp new_deadline(:infinity), do: :infinity
  defp new_deadline(timeout), do: now_us() + timeout * 1_000

  defp remaining_budget(:infinity), do: {:ok, :infinity}

  defp remaining_budget(deadline) do
    case remaining_ms(deadline) do
      0 -> {:error, Error.new(:tls_failed, :timeout)}
      remaining -> {:ok, remaining}
    end
  end

  defp remaining_ms(deadline) do
    max(div(deadline - now_us() + 999, 1_000), 0)
  end

  defp now_us do
    case Process.get({__MODULE__, :clock}) do
      clock_fun when is_function(clock_fun, 0) ->
        case clock_fun.() do
          us when is_integer(us) -> us
          _other -> System.monotonic_time(:microsecond)
        end

      _other ->
        System.monotonic_time(:microsecond)
    end
  end

  defp port_queue_size(sock) when is_port(sock) do
    case :erlang.port_info(sock, :queue_size) do
      {:queue_size, size} -> size
      _closed -> 0
    end
  end

  # OTP `:socket`-backend handles have no port queue.
  defp port_queue_size(_sock), do: 0

  defp get_send_opts(%__MODULE__{mode: mode, socket: sock} = socket) do
    if closed?(socket) do
      {:error, Error.new(:closed)}
    else
      case options_module(mode).getopts(sock, @send_opt_keys) do
        {:ok, opts} ->
          {:ok,
           [
             send_timeout: Keyword.get(opts, :send_timeout, :infinity),
             send_timeout_close: Keyword.get(opts, :send_timeout_close, false)
           ]}

        {:error, reason} ->
          {:error, Error.from_reason(reason)}
      end
    end
  end

  defp set_send_opts(%__MODULE__{mode: mode, socket: sock} = socket, opts) do
    case options_module(mode).setopts(sock, opts) do
      :ok -> :ok
      {:error, _reason} -> {:error, Error.new(if closed?(socket), do: :closed, else: :einval)}
    end
  end

  defp raw_send(%__MODULE__{mode: mode, socket: sock}, payload) do
    case socket_module(mode).send(sock, payload) do
      :ok -> :ok
      {:error, reason} -> {:error, Error.from_reason(reason)}
    end
  end

  # Closes with `SO_LINGER {true, 0}` so queued bytes are discarded instead of
  # `close/1` blocking while it tries to flush them to a stalled peer.
  defp abort_close(%__MODULE__{mode: :tcp, socket: sock}), do: abort_close_tcp(sock)

  defp abort_close(%__MODULE__{mode: :ssl, socket: ssl_sock, transport_socket: tcp_sock}) do
    if tcp_sock != nil, do: abort_close_tcp(tcp_sock)
    _ = :ssl.close(ssl_sock, 0)
    :ok
  end

  defp abort_close_tcp(sock) do
    linger_result =
      try do
        :inet.setopts(sock, linger: {true, 0})
      catch
        kind, :badarg when kind in [:error, :exit] -> {:error, :einval}
      end

    case linger_result do
      :ok ->
        _ = :gen_tcp.close(sock)

      {:error, _already_closed} when is_port(sock) ->
        try do
          :erlang.port_close(sock)
        catch
          :error, :badarg -> :ok
        end

      {:error, _} ->
        _ = :gen_tcp.shutdown(sock, :read_write)
        _ = :gen_tcp.close(sock)
    end

    :ok
  end

  defp closed?(%__MODULE__{mode: :tcp, socket: sock}) when is_port(sock) do
    :erlang.port_info(sock) == :undefined
  end

  defp closed?(%__MODULE__{mode: :tcp, socket: {:"$inet", _mod, {pid, _ref}}})
       when is_pid(pid) do
    not Process.alive?(pid)
  end

  defp closed?(%__MODULE__{}), do: false

  # ---------------------------------------------------------------------------
  # Options & TLS helpers
  # ---------------------------------------------------------------------------

  defp socket_module(:tcp), do: :gen_tcp
  defp socket_module(:ssl), do: :ssl

  defp options_module(:tcp), do: :inet
  defp options_module(:ssl), do: :ssl

  defp validate_setopt!({:active, mode}) when mode in [false, :once, true], do: :ok
  defp validate_setopt!(:binary), do: :ok
  defp validate_setopt!({:mode, :binary}), do: :ok
  defp validate_setopt!({:packet, :raw}), do: :ok
  defp validate_setopt!({:header, 0}), do: :ok
  defp validate_setopt!({:deliver, :term}), do: :ok

  defp validate_setopt!({key, _val}) when is_atom(key) and key not in [:active | @framing_opts],
    do: :ok

  defp validate_setopt!(opt) do
    raise ArgumentError, "unsupported socket option for raw binary framing: #{inspect(opt)}"
  end

  defp prepare_ssl_options(%PairRecord{} = record), do: PairRecord.ssl_options(record)
  defp prepare_ssl_options(map) when is_map(map), do: PairRecord.ssl_options(map)

  defp prepare_ssl_options(opts) when is_list(opts) do
    :ok = validate_ssl_option_list!(opts, 0)
    {:ok, maybe_default_reuse_sessions(opts)}
  end

  defp maybe_default_reuse_sessions(opts) do
    if has_ssl_opt?(opts, :reuse_sessions) or tls13_only?(opts) do
      opts
    else
      [{:reuse_sessions, false} | opts]
    end
  end

  defp has_ssl_opt?(opts, key) do
    Enum.any?(opts, &match?({^key, _}, &1))
  end

  defp tls13_only?(opts) do
    case configured_ssl_versions(opts) do
      [:"tlsv1.3" | rest] -> all_tls13?(rest)
      _other -> false
    end
  end

  defp all_tls13?([]), do: true
  defp all_tls13?([:"tlsv1.3" | rest]), do: all_tls13?(rest)
  defp all_tls13?(_other), do: false

  defp configured_ssl_versions(opts) do
    case fetch_last_ssl_opt(opts, :versions) do
      {:ok, versions} ->
        versions

      :error ->
        protocol =
          case fetch_last_ssl_opt(opts, :protocol) do
            {:ok, protocol} -> protocol
            :error -> :tls
          end

        default_supported_ssl_versions(protocol)
    end
  end

  defp default_supported_ssl_versions(:dtls),
    do: Keyword.get(:ssl.versions(), :supported_dtls, [])

  defp default_supported_ssl_versions(_protocol),
    do: Keyword.get(:ssl.versions(), :supported, [])

  defp fetch_last_ssl_opt(opts, key) do
    Enum.reduce(opts, :error, fn
      {^key, value}, _acc -> {:ok, value}
      _other, acc -> acc
    end)
  end

  # Raised messages name the offending index only: option values may hold
  # key material.
  defp validate_ssl_option_list!([], _idx), do: :ok

  defp validate_ssl_option_list!([{:handshake, mode} | _rest], _idx) when mode != :full do
    raise ArgumentError, "paused TLS handshakes (handshake: :hello) are not supported"
  end

  defp validate_ssl_option_list!([opt | rest], idx)
       when is_atom(opt) or (is_tuple(opt) and tuple_size(opt) == 2 and is_atom(elem(opt, 0))) do
    validate_ssl_option_list!(rest, idx + 1)
  end

  defp validate_ssl_option_list!(_invalid, idx) do
    raise ArgumentError, "invalid :ssl option at index #{idx}"
  end

  defp ssl_connect(tcp_sock, ssl_opts, timeout) do
    :ssl.connect(tcp_sock, ssl_opts, timeout)
  catch
    # Raised while OTP validates malformed option values. The original
    # exception would carry the options (and any key material) into logs.
    :error, _reason -> raise ArgumentError, "invalid :ssl options"
    :exit, {:timeout, _} -> {:error, :timeout}
    :exit, _reason -> {:error, :invalid_ssl_options}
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
        opt when opt in [:binary, :list] -> true
        {key, _} when key in [:active | @framing_opts] -> true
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

  defp redact_ssl_term([head | tail]), do: [redact_ssl_term(head) | redact_ssl_term(tail)]
  defp redact_ssl_term(other), do: other
end
