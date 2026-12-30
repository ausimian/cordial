defmodule Cordial.Options do
  @moduledoc false

  alias Cordial.Transport.{PairRecord, Socket}
  alias Cordial.Wire.MuxFrame

  @timeout [timeout: [type: :timeout]]
  @endpoint [
    endpoint: [type: :any],
    transport: [type: {:custom, __MODULE__, :module, [:connect, 2]}]
  ]
  @route @timeout ++ @endpoint
  @mux_frame [max_frame_size: [type: {:in, MuxFrame.header_size()..0xFFFF_FFFF}]]
  @codec [codec: [type: {:custom, __MODULE__, :codec, []}]]
  @name [name: [type: {:custom, __MODULE__, :name, []}]]
  @supervisor [supervisor: [type: {:custom, __MODULE__, :supervisor, []}]]
  @credentials [pair_record: [type: {:custom, __MODULE__, :pair_record, []}]]
  @optional_frame [max_frame_size: [type: {:or, [{:in, [nil]}, {:in, 0..0xFFFF_FFFF}]}]]
  @connection @route ++ @optional_frame
  @string [type: {:custom, __MODULE__, :string, []}]
  @filter [type: {:or, [{:in, [nil]}, @string[:type]]}]
  @ids [host_id: @string, system_buid: @string]
  @service @route ++ @credentials
  @worker @service ++ @supervisor
  @entry_size [max_frame_size: [type: {:or, [{:in, [nil]}, :non_neg_integer]}]]
  @active [active: [type: {:or, [:non_neg_integer, {:in, [true, false, :once]}]}]]

  @operations %{
    timeout: @timeout,
    discovery: @route ++ @mux_frame,
    monitor: @endpoint ++ @mux_frame ++ @codec ++ @name ++ [stop_on_close?: [type: :boolean]],
    connect: @connection,
    get_value: @timeout ++ [domain: @filter, key: @filter],
    pair: @timeout ++ @credentials,
    start_session: @route ++ @credentials ++ @ids,
    ephemeral: @connection ++ @credentials ++ @ids,
    service: @service,
    ioregistry: @service ++ [plane: @filter, name: @filter, class: @filter],
    stream: @worker ++ [max_frame_size: [type: :non_neg_integer], recv_timeout: [type: :timeout]],
    push: @worker ++ @entry_size ++ @name ++ @active ++ [into: [type: :pid]],
    setopts: @active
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

  # NimbleOptions custom types. A registration's availability and a
  # supervisor's liveness are checked by OTP at startup.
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

  def supervisor(nil), do: {:error, "expected a server"}
  def supervisor(pid) when pid == self(), do: {:error, "cannot supervise self"}
  def supervisor(pid) when is_pid(pid), do: {:ok, pid}
  def supervisor({name, node} = value) when is_atom(name) and is_atom(node), do: {:ok, value}
  def supervisor(value), do: name(value)

  def pair_record(nil), do: {:ok, nil}
  def pair_record(%PairRecord{} = record), do: {:ok, record}
  def pair_record(map) when is_map(map) and not is_struct(map), do: {:ok, map}
  def pair_record(_), do: {:error, "expected a pair record"}

  def string(value) when is_binary(value) and value != "" do
    if String.valid?(value), do: {:ok, value}, else: {:error, "expected UTF-8"}
  end

  def string(_), do: {:error, "expected a non-empty string"}
end
