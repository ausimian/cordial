defmodule Cordial.Transport.SmolNet do
  @moduledoc """
  Layer 3 `Cordial.Transport` implementation over a `SmolNet` userspace TCP/IP
  stack (`SmolNet.Inet6.Tcp` / `SmolNet.Inet.Tcp`).

  Connects to `{:smolnet, stack, host, port}` endpoints over an existing
  `SmolNet` stack in raw passive binary mode with `nodelay: true`, normalizing
  socket operations, mid-stream TLS upgrades, finite writes, bounded TLS
  shutdown, and mailbox messages to match the `Cordial.Transport` contract.

  ## Optional Dependency

  `:smolnet` is an optional dependency of `:cordial`
  (`{:smolnet, "~> 0.8.0", optional: true}`). Consumers who only use `usbmuxd`
  and `lockdownd` services do not need to install `:smolnet` or its precompiled
  NIF. When `:smolnet` is not installed, `connect/2` returns
  `{:error, %Cordial.Error{reason: :transport_error, detail: :smolnet_unavailable}}`.
  Add `{:smolnet, "~> 0.8"}` to your application's `deps` to use this transport
  or iOS 17.4+ RSD tunnels.

  ## Unsupported Operations & Safeguards

    * **Exact passive reads:** `SmolNet.Inet6.Tcp` / `SmolNet.Inet.Tcp` return a
      short binary if a peer closes mid-read; `recv/3` converts any truncated
      read for `length > 0` into `{:error, %Cordial.Error{reason: :closed}}`.
    * **Hostnames & Unix sockets:** `SmolNet` does not resolve DNS names or
      open host OS sockets; `connect/2` requires an IPv4 or IPv6 address tuple.
    * **Unsupported socket options:** framing-breaking options (`:list`,
      `mode: :list`, non-`:raw` `:packet`, integer `:active`, non-zero
      `:header`, non-`:term` `:deliver`) raise `ArgumentError`; options
      unsupported by `SmolNet` at runtime (such as `:recbuf`, `:sndbuf`, or
      `:linger`) return `{:error, %Cordial.Error{reason: :transport_error, detail: :einval}}`.
    * **TLS safeguards:** `upgrade_tls/3` supports `%Cordial.Transport.PairRecord{}`,
      raw pair record maps, and prepared `:ssl` client options, enforces raw
      passive binary mode and the stack's `:cb_info`, defaults
      `reuse_sessions: false` for pre-TLS 1.3 configurations, rejects paused
      handshakes (`handshake: :hello`) and DTLS (`protocol: :dtls`), and
      redacts sensitive `:ssl` options from errors.
  """

  @behaviour Cordial.Transport

  use Cordial.Boundary,
    top_level?: true,
    deps: [Cordial.Error, Cordial.Transport, Cordial.Transport.PairRecord],
    exports: []

  @compile {:no_warn_undefined, [SmolNet, SmolNet.Inet.Tcp, SmolNet.Inet6.Tcp]}

  alias Cordial.Error
  alias Cordial.Transport.PairRecord

  @default_connect_timeout 5_000
  @default_tls_timeout 5_000
  @tls_close_timeout Cordial.Transport.default_close_timeout()
  @max_smolnet_timeout 4_294_967_295
  @send_chunk_size 65_536
  @send_opt_keys [:send_timeout, :send_timeout_close]
  @tcp_raw_passive_binary [:binary, active: false, packet: :raw, header: 0]
  @ssl_raw_passive_binary [:binary, active: false, packet: :raw, header: 0, deliver: :term]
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
  @type stack_ref :: term()
  @type endpoint :: {:smolnet, stack_ref(), :inet.ip_address(), 1..65_535}

  @type t :: %__MODULE__{
          mode: mode(),
          family: :inet | :inet6,
          socket: term(),
          transport_socket: term() | nil
        }

  @enforce_keys [:mode, :family, :socket]
  defstruct [:mode, :family, :socket, transport_socket: nil]

  defguardp is_timeout(timeout)
            when timeout == :infinity or (is_integer(timeout) and timeout >= 0)

  @doc """
  Returns `true` if the optional `:smolnet` dependency is loaded.
  """
  @spec available?() :: boolean()
  def available? do
    Code.ensure_loaded?(SmolNet)
  end

  @doc """
  Returns `true` if `socket` has been upgraded to TLS.
  """
  @spec tls?(t()) :: boolean()
  def tls?(%__MODULE__{mode: mode}), do: mode == :ssl

  # ---------------------------------------------------------------------------
  # Cordial.Transport callbacks
  # ---------------------------------------------------------------------------

  @doc """
  Opens a raw passive binary TCP connection over a `SmolNet` userspace stack
  within `timeout` milliseconds (or `:infinity`, default `5_000`).
  """
  @impl Cordial.Transport
  @spec connect(endpoint(), timeout()) :: {:ok, t()} | {:error, Error.t()}
  def connect(endpoint, timeout \\ @default_connect_timeout)

  def connect({:smolnet, stack, host, port}, timeout)
      when is_tuple(host) and is_integer(port) and port in 1..65_535 do
    if not is_timeout(timeout) do
      raise ArgumentError, "invalid timeout"
    end

    if not :inet.is_ip_address(host) do
      raise ArgumentError, "invalid smolnet endpoint"
    end

    with :ok <- ensure_smolnet_available() do
      if not is_struct(stack, SmolNet.Stack.Ref) do
        raise ArgumentError, "invalid smolnet endpoint"
      end

      {family, tcp_module} = family_and_module(host)

      connect_opts =
        [
          {:smolnet_stack, stack},
          family,
          {:nodelay, true}
          | @tcp_raw_passive_binary
        ]

      case tcp_module.connect(host, port, connect_opts, clamp_timeout(timeout)) do
        {:ok, sock} -> {:ok, %__MODULE__{mode: :tcp, family: family, socket: sock}}
        {:error, reason} -> {:error, Error.from_reason(reason)}
      end
    end
  end

  def connect(_endpoint, _timeout) do
    raise ArgumentError, "invalid smolnet endpoint"
  end

  @doc """
  Sends `payload` over `socket` within `timeout` (default `:infinity`).

  With `:infinity` the write runs under the socket's own `:send_timeout` and
  `:send_timeout_close` options. With a finite `timeout`, payloads are written
  in 64 KiB chunks bounded by an overall deadline and the socket's prior send
  options are restored afterwards; on failure or timeout, the socket is closed
  so a partial write cannot desynchronize later operations.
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
        if not closed?(socket), do: _ = set_send_opts(socket, saved_opts)
      end
    end
  end

  @doc """
  Receives `length` bytes from a passive-mode `socket` within `timeout`.

  When `length` is `0`, returns currently available bytes (`timeout: 0` polls
  immediately). When `length > 0`, returns exactly `length` bytes or an error
  (converting a mid-read peer EOF short binary into
  `{:error, %Cordial.Error{reason: :closed}}`).
  """
  @impl Cordial.Transport
  @spec recv(t(), non_neg_integer(), timeout()) :: {:ok, binary()} | {:error, Error.t()}
  def recv(%__MODULE__{mode: mode, socket: sock}, length, timeout \\ :infinity)
      when is_integer(length) and length >= 0 and is_timeout(timeout) do
    case socket_module(mode).recv(sock, length, clamp_timeout(timeout)) do
      {:ok, data} when length > 0 and is_binary(data) and byte_size(data) < length ->
        {:error, Error.new(:closed)}

      {:ok, data} when is_binary(data) ->
        {:ok, data}

      {:error, reason} ->
        {:error, Error.from_reason(reason)}
    end
  end

  @doc """
  Applies socket options. Options that would break raw passive binary framing
  raise `ArgumentError`; options unsupported by `SmolNet` return an explicit
  `{:error, %Cordial.Error{}}`.
  """
  @impl Cordial.Transport
  @spec setopts(t(), keyword()) :: :ok | {:error, Error.t()}
  def setopts(%__MODULE__{mode: mode, socket: sock}, opts) when is_list(opts) do
    Enum.each(opts, &validate_setopt!/1)
    effective_opts = normalize_setopts(mode, opts)

    case options_module(mode).setopts(sock, effective_opts) do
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
  Upgrades a plaintext `SmolNet` TCP socket to TLS via `:ssl.connect/3`,
  bounding credential preparation, socket setup, and the handshake by `timeout`
  (default `5_000`).

  Accepts a `%Cordial.Transport.PairRecord{}`, a raw `usbmuxd` pair record map,
  or prepared `:ssl` client options. Matches `Cordial.Transport.Socket` TLS
  safeguards: enforces raw passive binary mode and the stack's `:cb_info`,
  defaults `reuse_sessions: false` for pre-TLS 1.3 configurations, rejects
  paused handshakes (`handshake: :hello`) with `ArgumentError`, rejects DTLS
  (`protocol: :dtls`) with `:unsupported_protocol`, rejects unsupported
  credential terms with `:unsupported_credentials`, and redacts sensitive
  `:ssl` options from errors.
  """
  @impl Cordial.Transport
  @spec upgrade_tls(t(), Cordial.Transport.credentials(), timeout()) ::
          {:ok, t()} | {:error, Error.t()}
  def upgrade_tls(socket, credentials, timeout \\ @default_tls_timeout)

  def upgrade_tls(%__MODULE__{mode: :tcp, family: family, socket: tcp_sock}, credentials, timeout)
      when is_timeout(timeout) do
    deadline = new_deadline(timeout)

    with {:ok, ssl_opts} <- prepare_ssl_options(credentials),
         {:ok, _remaining} <- remaining_budget(deadline),
         :ok <- ensure_raw_passive_binary(tcp_sock),
         ssl_opts = enforce_ssl_options(ssl_opts, family),
         {:ok, remaining} <- remaining_budget(deadline) do
      case ssl_connect(tcp_sock, ssl_opts, clamp_timeout(remaining)) do
        {:ok, ssl_sock} ->
          {:ok,
           %__MODULE__{
             mode: :ssl,
             family: family,
             socket: ssl_sock,
             transport_socket: tcp_sock
           }}

        {:error, reason} ->
          {:error, Error.new(:tls_failed, sanitize_tls_error(reason))}
      end
    end
  end

  @doc """
  Closes `socket` idempotently.

  For TLS sockets, bounds shutdown to at most `min(timeout, 50)` milliseconds
  (interrupting `:ssl.close/2` via `:gen_tcp.shutdown(tcp, :read)` at the
  deadline, matching `Cordial.Transport.Socket`).
  """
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

  # Test-only clock override so deadline-expiry paths can be exercised
  # deterministically without sleeps.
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

  # ---------------------------------------------------------------------------
  # Availability & family helpers
  # ---------------------------------------------------------------------------

  defp ensure_smolnet_available do
    cond do
      not available?() ->
        {:error, Error.new(:transport_error, :smolnet_unavailable)}

      Process.whereis(SmolNet.Supervisor) == nil ->
        {:error, Error.new(:transport_error, :smolnet_not_started)}

      true ->
        :ok
    end
  end

  defp family_and_module(host) when tuple_size(host) == 8, do: {:inet6, SmolNet.Inet6.Tcp}
  defp family_and_module(_host), do: {:inet, SmolNet.Inet.Tcp}

  defp tcp_callback_module(:inet6), do: SmolNet.Inet6.Tcp
  defp tcp_callback_module(:inet), do: SmolNet.Inet.Tcp

  defp socket_module(:tcp), do: :gen_tcp
  defp socket_module(:ssl), do: :ssl

  defp options_module(:tcp), do: :inet
  defp options_module(:ssl), do: :ssl

  defp clamp_timeout(:infinity), do: :infinity
  defp clamp_timeout(timeout) when timeout > @max_smolnet_timeout, do: @max_smolnet_timeout
  defp clamp_timeout(timeout), do: timeout

  # ---------------------------------------------------------------------------
  # Timed send
  # ---------------------------------------------------------------------------

  defp timed_send(socket, payload, timeout) do
    deadline = new_deadline(timeout)

    case send_chunks(socket, IO.iodata_to_binary(payload), deadline, true) do
      :ok ->
        :ok

      {:error, _} = err ->
        :ok = close(socket, 0)
        err
    end
  end

  defp send_chunks(socket, data, deadline, first?) do
    {chunk, rest} = split_chunk(data)

    with {:ok, timeout} <- chunk_timeout(deadline, first?),
         :ok <-
           set_send_opts(socket,
             send_timeout: clamp_timeout(timeout),
             send_timeout_close: true
           ),
         :ok <- raw_send(socket, chunk) do
      if rest == <<>> do
        :ok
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
      {:error, reason} -> {:error, send_opt_error(socket, reason)}
    end
  end

  defp send_opt_error(socket, reason) do
    if closed?(socket), do: Error.new(:closed), else: Error.from_reason(reason)
  end

  defp raw_send(%__MODULE__{mode: mode, socket: sock}, payload) do
    case socket_module(mode).send(sock, payload) do
      :ok -> :ok
      {:error, reason} -> {:error, normalize_send_error(reason)}
    end
  end

  # SmolNet returns `{reason, unsent_remainder}` when a write fails or times out
  # after partially queuing data. Strip the unsent binary so errors stay
  # structured and `:timeout` / `:closed` preserve their canonical reasons.
  defp normalize_send_error({reason, remainder})
       when is_atom(reason) and is_binary(remainder) do
    Error.from_reason(reason)
  end

  defp normalize_send_error(reason), do: Error.from_reason(reason)

  defp closed?(%__MODULE__{mode: :tcp, socket: {:"$inet", _mod, pid}}) when is_pid(pid) do
    not Process.alive?(pid)
  end

  defp closed?(%__MODULE__{}), do: false

  # ---------------------------------------------------------------------------
  # Bounded TLS shutdown
  # ---------------------------------------------------------------------------

  defp close_tls(sock, nil, timeout) do
    _ = :ssl.close(sock, timeout)
    :ok
  end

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

  # ---------------------------------------------------------------------------
  # Deadlines
  # ---------------------------------------------------------------------------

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

  # ---------------------------------------------------------------------------
  # Option & TLS helpers
  # ---------------------------------------------------------------------------

  defp validate_setopt!({:active, mode}) when mode in [false, :once, true], do: :ok
  defp validate_setopt!(:binary), do: :ok
  defp validate_setopt!({:mode, :binary}), do: :ok
  defp validate_setopt!({:packet, :raw}), do: :ok
  defp validate_setopt!({:header, 0}), do: :ok
  defp validate_setopt!({:deliver, :term}), do: :ok

  defp validate_setopt!({key, _val}) when is_atom(key) and key not in [:active | @framing_opts],
    do: :ok

  defp validate_setopt!({key, _val}) when is_atom(key) do
    raise ArgumentError, "unsupported socket option #{inspect(key)} for raw binary framing"
  end

  defp validate_setopt!(_opt) do
    raise ArgumentError, "unsupported socket option for raw binary framing"
  end

  # SmolNet TCP sockets always deliver `:term` messages and do not recognize
  # `:deliver` in `setopts/2`.
  defp normalize_setopts(:tcp, opts) do
    Enum.reject(opts, &(&1 == {:deliver, :term}))
  end

  defp normalize_setopts(:ssl, opts), do: opts

  defp prepare_ssl_options(%PairRecord{} = record), do: PairRecord.ssl_options(record)

  defp prepare_ssl_options(map) when is_map(map) and not is_struct(map),
    do: PairRecord.ssl_options(map)

  defp prepare_ssl_options(opts) when is_list(opts) do
    :ok = validate_ssl_option_list!(opts, 0)

    if fetch_last_ssl_opt(opts, :protocol) == {:ok, :dtls} do
      {:error, Error.new(:tls_failed, :unsupported_protocol)}
    else
      {:ok, maybe_default_reuse_sessions(opts)}
    end
  end

  defp prepare_ssl_options(_other) do
    {:error, Error.new(:tls_failed, :unsupported_credentials)}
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
      {:ok, versions} -> versions
      :error -> Keyword.get(:ssl.versions(), :supported, [])
    end
  end

  defp fetch_last_ssl_opt(opts, key) do
    Enum.reduce(opts, :error, fn
      {^key, value}, _acc -> {:ok, value}
      _other, acc -> acc
    end)
  end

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

  defp ensure_raw_passive_binary(tcp_sock) do
    case :inet.setopts(tcp_sock, @tcp_raw_passive_binary) do
      :ok -> :ok
      {:error, reason} -> {:error, Error.new(:tls_failed, reason)}
    end
  end

  defp enforce_ssl_options(ssl_opts, family) do
    cb_info = {tcp_callback_module(family), :tcp, :tcp_closed, :tcp_error}

    filtered =
      Enum.reject(ssl_opts, fn
        opt when opt in [:binary, :list] -> true
        {key, _} when key in [:active, :cb_info | @framing_opts] -> true
        _other -> false
      end)

    [{:cb_info, cb_info} | @ssl_raw_passive_binary ++ filtered]
  end

  defp ssl_connect(tcp_sock, ssl_opts, timeout) do
    :ssl.connect(tcp_sock, ssl_opts, timeout)
  catch
    :error, _reason -> raise ArgumentError, "invalid :ssl options"
    :exit, {:timeout, _} -> {:error, :timeout}
    :exit, _reason -> {:error, :invalid_ssl_options}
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
