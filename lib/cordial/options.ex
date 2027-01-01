defmodule Cordial.Options do
  @moduledoc false

  alias Cordial.Machine.Backoff
  alias Cordial.Transport.{PairRecord, Socket}
  alias Cordial.Wire.{AFCFrame, CDTunnel, MuxFrame}

  @timeout [timeout: [type: :timeout]]
  @endpoint [
    endpoint: [type: :any],
    transport: [type: {:custom, __MODULE__, :module, [:connect, 2]}]
  ]
  @route @timeout ++ @endpoint
  @mux_frame [max_frame_size: [type: {:in, MuxFrame.header_size()..0xFFFF_FFFF}]]
  @afc_frame [max_frame_size: [type: {:in, AFCFrame.header_size()..0xFFFF_FFFF}]]
  @codec [codec: [type: {:custom, __MODULE__, :codec, []}]]
  @name [name: [type: {:custom, __MODULE__, :name, []}]]
  @credentials [pair_record: [type: {:custom, __MODULE__, :pair_record, []}]]
  @optional_frame [max_frame_size: [type: {:or, [{:in, [nil]}, {:in, 0..0xFFFF_FFFF}]}]]
  @connection @route ++ @optional_frame
  @string [type: {:custom, __MODULE__, :string, []}]
  @filter [type: {:or, [{:in, [nil]}, @string[:type]]}]
  @ids [host_id: @string, system_buid: @string]
  @service @route ++ @credentials
  @ephemeral @connection ++ @credentials ++ @ids
  @entry_size [max_frame_size: [type: {:or, [{:in, [nil]}, :non_neg_integer]}]]
  @active [active: [type: {:or, [:non_neg_integer, {:in, [true, false, :once]}]}]]
  @reconnect [reconnect: [type: {:custom, __MODULE__, :reconnect, []}]]
  @rsd_tunnel [
    mtu: [type: {:in, CDTunnel.min_mtu()..CDTunnel.max_mtu()}],
    consumer: [type: {:custom, __MODULE__, :local_pid, []}],
    stack_opts: [type: {:custom, __MODULE__, :smolnet_stack_opts, []}]
  ]
  @rsd_open [
    mtu: [type: {:in, CDTunnel.min_mtu()..CDTunnel.max_mtu()}],
    uuid: [type: {:custom, __MODULE__, :uuid, []}],
    handshake: [type: :boolean]
  ]
  @allowed_stack_opt_keys [:egress_credit, :limits, :test_tcp_timers]
  @max_egress_credit 0xFFFF_FFFF

  @backoff_defaults Backoff.defaults()
  @max_timer_ms Backoff.max_timer_ms()
  @reconnect_defaults [
    initial_delay: @backoff_defaults[:initial_delay],
    max_delay: @backoff_defaults[:max_delay],
    jitter: @backoff_defaults[:jitter_permille] / 1000,
    max_attempts: @backoff_defaults[:max_attempts],
    retry_initial?: false
  ]
  @reconnect_keys Keyword.keys(@reconnect_defaults)

  @operations %{
    timeout: @timeout,
    discovery: @route ++ @mux_frame,
    monitor:
      @route ++
        @mux_frame ++
        @codec ++
        @name ++
        @reconnect ++
        [stop_on_close?: [type: :boolean], trap_exit?: [type: :boolean]],
    connect: @connection,
    get_value: @timeout ++ [domain: @filter, key: @filter],
    pair: @timeout ++ @credentials,
    start_session: @route ++ @credentials ++ @ids,
    ephemeral: @ephemeral,
    service: @service,
    ioregistry: @service ++ [plane: @filter, name: @filter, class: @filter],
    stream:
      @service ++ [max_frame_size: [type: :non_neg_integer], recv_timeout: [type: :timeout]],
    push: @service ++ @entry_size ++ @name ++ @active ++ [into: [type: :pid]],
    setopts: @active,
    afc_channel: @afc_frame,
    afc_open: @service ++ [service: @string] ++ @afc_frame,
    afc_read_file:
      @timeout ++
        [
          max_bytes: [type: :non_neg_integer],
          chunk_size: [type: {:in, 1..0xFFFF_FFFF_FFFF_FFFF}]
        ],
    rsd_tunnel_ephemeral: @ephemeral ++ @rsd_tunnel,
    rsd_tunnel_service: @service ++ @rsd_tunnel,
    rsd_open_ephemeral: @ephemeral ++ @rsd_open,
    rsd_open_service: @service ++ @rsd_open,
    rsd_service: @timeout
  }

  @schemas Map.new(@operations, fn {operation, schema} ->
             redacted = Keyword.new(schema, fn {key, spec} -> {key, [redact: true] ++ spec} end)
             {operation, NimbleOptions.new!(redacted)}
           end)

  @spec validate!(term(), atom()) :: keyword()
  def validate!(opts, operation) do
    unless Keyword.keyword?(opts), do: raise(ArgumentError, "expected a keyword list of options")

    # Preserve Keyword.get/3 semantics before validation or delegation.
    opts = Enum.uniq_by(opts, &elem(&1, 0))

    case NimbleOptions.validate(opts, Map.fetch!(@schemas, operation)) do
      {:ok, validated} -> validated
      {:error, %{key: :reconnect, message: msg}} -> invalid_reconnect!(msg)
      {:error, %{key: [key | _]}} -> invalid!(key)
      {:error, %{key: key}} -> invalid!(key)
    end
  end

  def fetch_timeout!(opts, default) do
    opts |> validate!(:timeout) |> Keyword.get(:timeout, default)
  end

  def take(opts, operation),
    do: Keyword.take(opts, Keyword.keys(Map.fetch!(@operations, operation)))

  def service_opts(opts), do: take(opts, :service)

  # Custom transports own their endpoint format. Check the socket endpoint
  # only once the effective transport is known.
  def validate_endpoint!(opts) do
    if Keyword.get(opts, :transport, Socket) == Socket do
      Socket.normalize_endpoint!(Keyword.get(opts, :endpoint, Socket.default_endpoint()))
    end

    opts
  end

  @spec timeout!(term()) :: timeout()
  def timeout!(:infinity), do: :infinity
  def timeout!(timeout) when is_integer(timeout) and timeout >= 0, do: timeout
  def timeout!(_invalid), do: invalid!(:timeout)

  def invalid!(key), do: raise(ArgumentError, "invalid #{inspect(key)} option")

  # NimbleOptions custom types. A registration's availability is checked by OTP
  # at startup.
  def module(mod, fun, arity) when is_atom(mod) do
    if Code.ensure_loaded?(mod) and function_exported?(mod, fun, arity),
      do: {:ok, mod},
      else: {:error, "expected a callback module"}
  end

  def module(_, _, _), do: {:error, "expected a callback module"}

  def codec(mod) when is_atom(mod) do
    callbacks = Cordial.Codec.behaviour_info(:callbacks)

    if Code.ensure_loaded?(mod) and
         Enum.all?(callbacks, fn {fun, arity} -> function_exported?(mod, fun, arity) end),
       do: {:ok, mod},
       else: {:error, "expected a codec module"}
  end

  def codec(_), do: {:error, "expected a codec module"}

  def name(nil), do: {:ok, nil}
  def name(value) when is_atom(value) and value not in [:undefined, true, false], do: {:ok, value}
  def name({:global, _} = value), do: {:ok, value}

  def name({:via, mod, _} = value) when is_atom(mod) and mod not in [nil, true, false],
    do: {:ok, value}

  def name(_), do: {:error, "expected a registration name"}

  def pair_record(nil), do: {:ok, nil}
  def pair_record(%PairRecord{} = record), do: {:ok, record}
  def pair_record(map) when is_map(map) and not is_struct(map), do: {:ok, map}
  def pair_record(_), do: {:error, "expected a pair record"}

  def string(value) when is_binary(value) and value != "" do
    if String.valid?(value), do: {:ok, value}, else: {:error, "expected UTF-8"}
  end

  def string(_), do: {:error, "expected a non-empty string"}

  def local_pid(pid) when is_pid(pid) and node(pid) == node(), do: {:ok, pid}
  def local_pid(_), do: {:error, "expected a local pid"}

  def uuid(<<_::binary-size(16)>> = value), do: {:ok, value}
  def uuid(_), do: {:error, "expected a 16-byte binary"}

  def smolnet_stack_opts(opts) when is_list(opts) do
    if Keyword.keyword?(opts) and validate_stack_opts_entries(opts) do
      {:ok, Enum.uniq_by(opts, &elem(&1, 0))}
    else
      {:error, "invalid stack options"}
    end
  end

  def smolnet_stack_opts(_), do: {:error, "expected a keyword list"}

  defp validate_stack_opts_entries([]), do: true

  defp validate_stack_opts_entries([{key, val} | rest]) when key in @allowed_stack_opt_keys do
    valid_stack_opt_value?(key, val) and validate_stack_opts_entries(rest)
  end

  defp validate_stack_opts_entries(_invalid), do: false

  defp valid_stack_opt_value?(:egress_credit, {packets, bytes})
       when is_integer(packets) and packets in 1..@max_egress_credit and
              is_integer(bytes) and bytes in 1..@max_egress_credit,
       do: true

  defp valid_stack_opt_value?(:egress_credit, _invalid), do: false
  defp valid_stack_opt_value?(:limits, map) when is_map(map) and not is_struct(map), do: true
  defp valid_stack_opt_value?(:limits, _invalid), do: false

  defp valid_stack_opt_value?(:test_tcp_timers, map) when is_map(map) and not is_struct(map),
    do: true

  defp valid_stack_opt_value?(:test_tcp_timers, _invalid), do: false

  def reconnect(false), do: {:ok, false}
  def reconnect(true), do: {:ok, true}

  def reconnect(opts) when is_list(opts) do
    if Keyword.keyword?(opts) do
      opts
      |> Enum.uniq_by(&elem(&1, 0))
      |> validate_reconnect_opts()
    else
      {:error, "expected a boolean or keyword list"}
    end
  end

  def reconnect(_), do: {:error, "expected a boolean or keyword list"}

  @spec normalize_reconnect(false | true | keyword()) ::
          false
          | %{
              initial_delay: pos_integer(),
              max_delay: pos_integer(),
              jitter_permille: non_neg_integer(),
              max_attempts: pos_integer() | :infinity,
              retry_initial?: boolean()
            }
  def normalize_reconnect(false), do: false
  def normalize_reconnect(true), do: normalize_reconnect([])

  def normalize_reconnect(opts) when is_list(opts) do
    merged = Keyword.merge(@reconnect_defaults, opts)

    %{
      initial_delay: merged[:initial_delay],
      max_delay: merged[:max_delay],
      jitter_permille: round(merged[:jitter] * 1000),
      max_attempts: merged[:max_attempts],
      retry_initial?: merged[:retry_initial?]
    }
  end

  @spec invalid_reconnect!(String.t()) :: no_return()
  defp invalid_reconnect!(msg) do
    if String.contains?(msg, "max_delay must be >= initial_delay") do
      raise ArgumentError, "invalid :reconnect option (:max_delay must be >= :initial_delay)"
    else
      invalid!(:reconnect)
    end
  end

  defp validate_reconnect_opts(opts) do
    with true <- Enum.all?(opts, fn {key, _val} -> key in @reconnect_keys end),
         initial_delay = Keyword.get(opts, :initial_delay, @reconnect_defaults[:initial_delay]),
         max_delay = Keyword.get(opts, :max_delay, @reconnect_defaults[:max_delay]),
         jitter = Keyword.get(opts, :jitter, @reconnect_defaults[:jitter]),
         max_attempts = Keyword.get(opts, :max_attempts, @reconnect_defaults[:max_attempts]),
         retry_initial? = Keyword.get(opts, :retry_initial?, @reconnect_defaults[:retry_initial?]),
         true <-
           is_integer(initial_delay) and initial_delay > 0 and initial_delay <= @max_timer_ms,
         true <- is_integer(max_delay) and max_delay > 0 and max_delay <= @max_timer_ms,
         :ok <- check_delay_order(initial_delay, max_delay),
         true <- is_number(jitter) and jitter >= 0 and jitter <= 1,
         true <- max_attempts == :infinity or (is_integer(max_attempts) and max_attempts > 0),
         true <- is_boolean(retry_initial?) do
      {:ok, opts}
    else
      {:error, reason} -> {:error, reason}
      _ -> {:error, "invalid reconnect options"}
    end
  end

  defp check_delay_order(initial_delay, max_delay) when max_delay >= initial_delay, do: :ok

  defp check_delay_order(_initial_delay, _max_delay),
    do: {:error, "max_delay must be >= initial_delay"}
end
