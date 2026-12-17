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
  @send_chunk_size 65_536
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
          socket: :gen_tcp.socket() | :ssl.sslsocket(),
          transport_socket: :gen_tcp.socket() | nil
        }

  @enforce_keys [:mode, :socket]
  defstruct [:mode, :socket, transport_socket: nil]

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
  def send(%__MODULE__{mode: mode, socket: sock}, payload)
      when mode in [:tcp, :ssl] and (is_binary(payload) or is_list(payload)) do
    raw_send(mode, sock, payload)
  end

  def send(%__MODULE__{}, _payload) do
    {:error, Error.new(:transport_error, :einval)}
  end

  def send(_invalid, _payload) do
    {:error, Error.new(:transport_error, :invalid_socket)}
  end

  @doc """
  Sends `payload` over `socket` within `timeout`.

  When `timeout` is a finite integer, temporarily applies `:send_timeout` and
  `:send_timeout_close` for the duration of the send (writing payloads larger
  than 64 KiB in chunks against the shared deadline), closes `socket` on
  timeout or mid-payload failure so partially written bytes cannot desynchronize
  subsequent operations, and restores the socket's prior `:send_timeout` and
  `:send_timeout_close` options when the socket remains open.
  """
  @spec send(t(), iodata(), timeout()) :: :ok | {:error, Error.t()}
  def send(%__MODULE__{mode: mode} = socket, payload, timeout)
      when mode in [:tcp, :ssl] and
             (is_binary(payload) or is_list(payload)) and
             (timeout == :infinity or (is_integer(timeout) and timeout >= 0)) do
    deadline = send_deadline(timeout)

    with {:ok, size} <- measure_iodata(payload) do
      do_send_with_timeout(socket, payload, size, deadline)
    end
  end

  def send(%__MODULE__{}, payload, timeout)
      when (is_binary(payload) or is_list(payload)) and
             not (timeout == :infinity or (is_integer(timeout) and timeout >= 0)) do
    {:error, Error.new(:invalid_option, {:timeout, timeout})}
  end

  def send(%__MODULE__{}, _payload, _timeout) do
    {:error, Error.new(:transport_error, :einval)}
  end

  def send(_invalid, _payload, _timeout) do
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
  @impl Cordial.Transport
  @spec upgrade_tls(t(), Cordial.Transport.credentials(), timeout()) ::
          {:ok, t()} | {:error, Error.t()}
  def upgrade_tls(%__MODULE__{mode: :tcp, socket: tcp_sock}, credentials, timeout)
      when timeout == :infinity or (is_integer(timeout) and timeout >= 0) do
    with {:ok, raw_ssl_opts} <- prepare_ssl_options(credentials),
         :ok <- ensure_raw_passive_binary(tcp_sock) do
      ssl_opts = enforce_raw_passive_binary(raw_ssl_opts)

      try do
        case :ssl.connect(tcp_sock, ssl_opts, timeout) do
          {:ok, ssl_sock} ->
            {:ok, %__MODULE__{mode: :ssl, socket: ssl_sock, transport_socket: tcp_sock}}

          {:error, reason} ->
            {:error, Error.new(:tls_failed, sanitize_tls_error(reason))}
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
      extract_keyword_connect_timeout(opts)
    else
      {:error, Error.new(:invalid_option, opts)}
    end
  end

  defp extract_keyword_connect_timeout(opts) do
    case Keyword.keys(opts) -- [:timeout] do
      [] ->
        validate_connect_timeout(Keyword.get(opts, :timeout, @default_connect_timeout))

      [unknown | _] ->
        {:error, Error.new(:invalid_option, {unknown, Keyword.fetch!(opts, unknown)})}
    end
  end

  defp validate_connect_timeout(:infinity), do: {:ok, :infinity}

  defp validate_connect_timeout(timeout) when is_integer(timeout) and timeout >= 0,
    do: {:ok, timeout}

  defp validate_connect_timeout(timeout),
    do: {:error, Error.new(:invalid_option, {:timeout, timeout})}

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
        connect_hostname_fallback(host, port, opts, fallback, deadline, primary_reason)
    end
  end

  defp connect_hostname_fallback(host, port, opts, fallback, deadline, primary_reason) do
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
    fun.()
  catch
    :exit, :badarg -> {:error, :einval}
    :error, :badarg -> {:error, :einval}
  end

  defp raw_send(:tcp, sock, payload) do
    safe_send(fn -> :gen_tcp.send(sock, payload) end)
  end

  defp raw_send(:ssl, sock, payload) do
    safe_send(fn -> :ssl.send(sock, payload) end)
  end

  defp safe_send(fun) do
    case fun.() do
      :ok -> :ok
      {:error, reason} -> {:error, normalize_error(reason)}
    end
  catch
    :exit, :badarg -> {:error, Error.new(:transport_error, :einval)}
    :error, :badarg -> {:error, Error.new(:transport_error, :einval)}
  end

  defp measure_iodata(payload) when is_binary(payload), do: {:ok, byte_size(payload)}

  defp measure_iodata(payload) when is_list(payload) do
    {:ok, :erlang.iolist_size(payload)}
  catch
    :error, :badarg -> {:error, Error.new(:transport_error, :einval)}
  end

  defp do_send_with_timeout(
         %__MODULE__{mode: mode, socket: sock} = socket,
         payload,
         size,
         deadline
       ) do
    prepared = prepare_send_payload(payload, size, deadline)

    with {:ok, prev_opts} <- get_send_timeout_opts(mode, sock),
         {:ok, initial_timeout} <- initial_send_timeout(deadline) do
      target_opts = target_send_timeout_opts(initial_timeout)

      run_send_with_opts(
        socket,
        prepared,
        size,
        deadline,
        initial_timeout,
        prev_opts,
        target_opts
      )
    end
  end

  defp run_send_with_opts(
         %__MODULE__{mode: mode, socket: sock},
         prepared,
         _size,
         :infinity,
         _initial_timeout,
         prev_opts,
         prev_opts
       ) do
    raw_send(mode, sock, prepared)
  end

  defp run_send_with_opts(
         %__MODULE__{mode: mode, socket: sock} = socket,
         prepared,
         size,
         deadline,
         initial_timeout,
         prev_opts,
         prev_opts
       ) do
    send_with_applied_timeout(socket, prepared, size, deadline, initial_timeout)
  after
    _ = set_send_timeout_opts(mode, sock, prev_opts)
  end

  defp run_send_with_opts(
         %__MODULE__{mode: mode, socket: sock} = socket,
         prepared,
         size,
         deadline,
         initial_timeout,
         prev_opts,
         target_opts
       ) do
    with :ok <- set_send_timeout_opts(mode, sock, target_opts) do
      try do
        send_with_applied_timeout(socket, prepared, size, deadline, initial_timeout)
      after
        _ = set_send_timeout_opts(mode, sock, prev_opts)
      end
    end
  end

  defp prepare_send_payload(payload, size, deadline)
       when deadline != :infinity and size > @send_chunk_size and is_list(payload) do
    :erlang.iolist_to_binary(payload)
  end

  defp prepare_send_payload(payload, _size, _deadline), do: payload

  defp send_with_applied_timeout(
         %__MODULE__{mode: mode, socket: sock},
         payload,
         _size,
         :infinity,
         _initial_timeout
       ) do
    raw_send(mode, sock, payload)
  end

  defp send_with_applied_timeout(
         %__MODULE__{mode: mode, socket: sock} = socket,
         payload,
         size,
         deadline,
         initial_timeout
       )
       when size <= @send_chunk_size do
    case raw_send(mode, sock, payload) do
      :ok ->
        flush_tcp_if_busy(socket, deadline, initial_timeout)

      {:error, %Error{reason: :timeout}} = err ->
        :ok = abort_close(socket)
        err

      {:error, _} = err ->
        err
    end
  end

  defp send_with_applied_timeout(socket, binary, size, deadline, initial_timeout) do
    case send_chunks(socket, binary, 0, size, deadline, initial_timeout) do
      {:ok, last_timeout} ->
        flush_tcp_if_busy(socket, deadline, last_timeout)

      {:error, _} = err ->
        err
    end
  end

  defp send_chunks(_socket, _binary, offset, total, _deadline, last_timeout)
       when offset >= total do
    {:ok, last_timeout}
  end

  defp send_chunks(
         %__MODULE__{} = socket,
         binary,
         offset,
         total,
         deadline,
         last_timeout
       ) do
    case next_chunk_timeout(deadline, offset, last_timeout) do
      :expired ->
        :ok = abort_close(socket)
        {:error, Error.new(:timeout)}

      chunk_timeout ->
        send_next_chunk(socket, binary, offset, total, deadline, last_timeout, chunk_timeout)
    end
  end

  defp send_next_chunk(
         %__MODULE__{mode: mode, socket: sock} = socket,
         binary,
         offset,
         total,
         deadline,
         last_timeout,
         chunk_timeout
       ) do
    case maybe_update_send_timeout(mode, sock, chunk_timeout, last_timeout) do
      :ok ->
        send_chunk_slice(socket, binary, offset, total, deadline, chunk_timeout)

      {:error, _} = err ->
        if offset > 0, do: :ok = abort_close(socket)
        err
    end
  end

  defp send_chunk_slice(
         %__MODULE__{mode: mode, socket: sock} = socket,
         binary,
         offset,
         total,
         deadline,
         chunk_timeout
       ) do
    chunk_len = min(@send_chunk_size, total - offset)
    chunk = binary_part(binary, offset, chunk_len)

    case raw_send(mode, sock, chunk) do
      :ok ->
        send_chunks(socket, binary, offset + chunk_len, total, deadline, chunk_timeout)

      {:error, %Error{reason: :timeout}} = err ->
        :ok = abort_close(socket)
        err

      {:error, _} = err ->
        if offset > 0, do: :ok = abort_close(socket)
        err
    end
  end

  defp flush_tcp_if_busy(%__MODULE__{mode: :ssl}, _deadline, _last_timeout), do: :ok

  defp flush_tcp_if_busy(%__MODULE__{mode: :tcp, socket: sock} = socket, deadline, last_timeout) do
    if tcp_queue_size(sock) > 0 do
      flush_timeout = flush_remaining_timeout(deadline)
      flush_busy_tcp(socket, flush_timeout, last_timeout)
    else
      :ok
    end
  end

  defp flush_busy_tcp(%__MODULE__{socket: sock} = socket, flush_timeout, last_timeout) do
    with :ok <- maybe_update_send_timeout(:tcp, sock, flush_timeout, last_timeout),
         :ok <- raw_send(:tcp, sock, <<>>) do
      :ok
    else
      {:error, _} = err ->
        :ok = abort_close(socket)
        err
    end
  end

  defp abort_close(%__MODULE__{mode: :tcp, socket: sock}) do
    abort_close_tcp(sock)
  end

  defp abort_close(%__MODULE__{mode: :ssl, socket: sock, transport_socket: tcp_sock}) do
    if tcp_sock != nil do
      :ok = abort_close_tcp(tcp_sock)
    else
      _ =
        set_send_timeout_opts(:ssl, sock,
          linger: {true, 0},
          send_timeout: 0,
          send_timeout_close: true
        )
    end

    _ = :ssl.close(sock)
    :ok
  end

  defp abort_close_tcp(sock) do
    linger_result =
      try do
        :inet.setopts(sock, linger: {true, 0})
      catch
        :exit, :badarg -> {:error, :einval}
        :error, :badarg -> {:error, :einval}
      end

    case linger_result do
      :ok ->
        _ = :gen_tcp.close(sock)

      {:error, _} when is_port(sock) ->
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

  defp send_deadline(:infinity), do: :infinity
  defp send_deadline(0), do: :zero
  defp send_deadline(timeout), do: connect_deadline(timeout)

  defp initial_send_timeout(:infinity), do: {:ok, :infinity}
  defp initial_send_timeout(:zero), do: {:ok, 0}

  defp initial_send_timeout(deadline) do
    case remaining_timeout(deadline) do
      :expired -> {:error, Error.new(:timeout)}
      ms -> {:ok, ms}
    end
  end

  defp next_chunk_timeout(:zero, _offset, _last_timeout), do: 0
  defp next_chunk_timeout(_deadline, 0, last_timeout), do: last_timeout
  defp next_chunk_timeout(deadline, _offset, _last_timeout), do: remaining_timeout(deadline)

  defp flush_remaining_timeout(:zero), do: 0

  defp flush_remaining_timeout(deadline) do
    case remaining_timeout(deadline) do
      :expired -> 0
      ms -> ms
    end
  end

  defp target_send_timeout_opts(:infinity),
    do: [send_timeout: :infinity, send_timeout_close: false]

  defp target_send_timeout_opts(timeout),
    do: [send_timeout: timeout, send_timeout_close: true]

  defp normalize_send_timeout_opts(opts) do
    [
      send_timeout: Keyword.get(opts, :send_timeout, :infinity),
      send_timeout_close: Keyword.get(opts, :send_timeout_close, false)
    ]
  end

  defp maybe_update_send_timeout(_mode, _sock, timeout, timeout), do: :ok

  defp maybe_update_send_timeout(mode, sock, timeout, _prev) do
    set_send_timeout_opts(mode, sock, send_timeout: timeout, send_timeout_close: true)
  end

  defp get_send_timeout_opts(:tcp, sock) do
    if tcp_closed?(sock) do
      {:error, Error.new(:closed)}
    else
      try do
        case :inet.getopts(sock, [:send_timeout, :send_timeout_close]) do
          {:ok, opts} ->
            {:ok, normalize_send_timeout_opts(opts)}

          {:error, :einval} ->
            if tcp_closed?(sock) do
              {:error, Error.new(:closed)}
            else
              {:error, Error.new(:transport_error, :einval)}
            end

          {:error, reason} ->
            {:error, normalize_error(reason)}
        end
      catch
        :exit, :badarg -> {:error, Error.new(:transport_error, :einval)}
        :error, :badarg -> {:error, Error.new(:transport_error, :einval)}
      end
    end
  end

  defp get_send_timeout_opts(:ssl, sock) do
    case :ssl.getopts(sock, [:send_timeout, :send_timeout_close]) do
      {:ok, opts} -> {:ok, normalize_send_timeout_opts(opts)}
      {:error, reason} -> {:error, normalize_error(reason)}
    end
  catch
    :exit, :badarg -> {:error, Error.new(:transport_error, :einval)}
    :error, :badarg -> {:error, Error.new(:transport_error, :einval)}
  end

  defp set_send_timeout_opts(:tcp, sock, opts) do
    case :inet.setopts(sock, opts) do
      :ok ->
        :ok

      {:error, :einval} ->
        if tcp_closed?(sock) do
          {:error, Error.new(:closed)}
        else
          {:error, Error.new(:transport_error, :einval)}
        end

      {:error, reason} ->
        {:error, normalize_error(reason)}
    end
  catch
    :exit, :badarg -> {:error, Error.new(:transport_error, :einval)}
    :error, :badarg -> {:error, Error.new(:transport_error, :einval)}
  end

  defp set_send_timeout_opts(:ssl, sock, opts) do
    case :ssl.setopts(sock, opts) do
      :ok -> :ok
      {:error, reason} -> {:error, normalize_error(reason)}
    end
  catch
    :exit, :badarg -> {:error, Error.new(:transport_error, :einval)}
    :error, :badarg -> {:error, Error.new(:transport_error, :einval)}
  end

  defp tcp_closed?(sock) when is_port(sock), do: :erlang.port_info(sock) == :undefined
  defp tcp_closed?({:"$inet", _mod, {pid, _ref}}) when is_pid(pid), do: not Process.alive?(pid)
  defp tcp_closed?(_sock), do: false

  defp tcp_queue_size(sock) when is_port(sock) do
    case :erlang.port_info(sock, :queue_size) do
      {:queue_size, size} -> size
      _ -> 0
    end
  end

  defp tcp_queue_size(_sock), do: 0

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
