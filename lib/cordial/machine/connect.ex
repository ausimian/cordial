defmodule Cordial.Machine.Connect do
  @moduledoc """
  Pure Sans-I/O state machine for the `usbmuxd` `Connect` handshake.
  """

  alias Cordial.Error
  alias Cordial.Wire.MuxFrame

  @type phase :: :idle | :connecting | :tunnel_ready | :closed

  @type action ::
          {:send, non_neg_integer(), map()}
          | {:reply, term(), :ok | {:error, Error.t()}}
          | :close

  @type t :: %__MODULE__{
          phase: phase(),
          tag: non_neg_integer() | nil,
          pending: term()
        }

  defstruct phase: :idle,
            tag: nil,
            pending: nil

  @doc """
  Creates a new `Connect` state machine in the `:idle` phase.
  """
  @spec new() :: t()
  def new, do: %__MODULE__{}

  @doc """
  Starts a `usbmuxd` `Connect` handshake to `device_id` on TCP `port`
  (byte-swapped via `MuxFrame.swap16/1`).
  """
  @spec start(t(), term(), non_neg_integer(), 0..65_535, non_neg_integer()) :: {t(), [action()]}
  def start(%__MODULE__{phase: :idle} = state, from, device_id, port, tag)
      when is_integer(device_id) and device_id >= 0 and
             is_integer(port) and port >= 0 and port <= 65_535 and
             is_integer(tag) and tag >= 0 do
    payload = %{
      "MessageType" => "Connect",
      "DeviceID" => device_id,
      "PortNumber" => MuxFrame.swap16(port),
      "ProgName" => "cordial",
      "ClientVersionString" => "cordial"
    }

    next_state = %{state | phase: :connecting, tag: tag, pending: from}
    {next_state, [{:send, tag, payload}]}
  end

  def start(%__MODULE__{} = state, from, _device_id, _port, _tag) do
    {state, [{:reply, from, {:error, Error.new(:invalid_state, state.phase)}}]}
  end

  @doc """
  Advances the `Connect` state machine on an incoming wire frame or transport event.
  """
  @spec step(t(), term()) :: {t(), [action()]}
  def step(
        %__MODULE__{phase: :connecting, tag: tag, pending: from} = state,
        {:frame, %{tag: tag, payload: %{"MessageType" => "Result", "Number" => 0}}}
      ) do
    next_state = %{state | phase: :tunnel_ready, pending: nil}
    {next_state, [{:reply, from, :ok}]}
  end

  def step(
        %__MODULE__{phase: :connecting, tag: tag, pending: from} = state,
        {:frame, %{tag: tag, payload: %{"MessageType" => "Result", "Number" => code}}}
      )
      when is_integer(code) and code != 0 do
    reason = MuxFrame.result_reason(code)
    next_state = %{state | phase: :closed, pending: nil}
    {next_state, [{:reply, from, {:error, Error.new(:usbmux_error, reason)}}, :close]}
  end

  def step(%__MODULE__{phase: :connecting, pending: from} = state, {:frame, _unexpected}) do
    next_state = %{state | phase: :closed, pending: nil}

    {next_state,
     [{:reply, from, {:error, Error.new(:invalid_frame, :unexpected_connect_response)}}, :close]}
  end

  def step(%__MODULE__{phase: :closed} = state, _event) do
    {state, []}
  end

  def step(%__MODULE__{pending: from} = state, :closed) do
    fail_and_close(state, from, Error.new(:closed))
  end

  def step(%__MODULE__{pending: from} = state, {:error, reason}) do
    fail_and_close(state, from, Error.new(:transport_error, reason))
  end

  def step(%__MODULE__{} = state, _other) do
    {state, []}
  end

  defp fail_and_close(state, nil, _err) do
    {%{state | phase: :closed, pending: nil}, [:close]}
  end

  defp fail_and_close(state, from, err) do
    {%{state | phase: :closed, pending: nil}, [{:reply, from, {:error, err}}, :close]}
  end
end
