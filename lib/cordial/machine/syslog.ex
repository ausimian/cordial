defmodule Cordial.Machine.Syslog do
  @moduledoc """
  Pure Sans-I/O credit-based state machine for `com.apple.syslog_relay`.

  Implements `:gen_tcp`-style `:active` flow control (`true | false | :once | n`)
  over `Wire.Buffer` (`:null` framing): the underlying socket is only armed when
  the local FIFO entry queue is empty and the consumer holds delivery credit.
  """

  alias Cordial.Error
  alias Cordial.Wire.Buffer

  @type phase :: :open | {:draining, Error.t()} | :closed
  @type active_mode :: true | false | :once | non_neg_integer()

  @type action ::
          {:deliver, binary()}
          | :notify_passive
          | :pull_socket
          | {:notify_error, Error.t()}
          | :notify_closed
          | :close

  @type t :: %__MODULE__{
          phase: phase(),
          active: active_mode(),
          socket_armed?: boolean(),
          buffer: Buffer.t(),
          queue: [binary()]
        }

  @default_max_frame_size 1024 * 1024

  defstruct phase: :open,
            active: :once,
            socket_armed?: false,
            buffer: %Buffer{format: :null, data: <<>>, max_frame_size: @default_max_frame_size},
            queue: []

  @doc """
  Creates a new `Syslog` state machine with the initial `:active` mode.
  """
  @spec new(active_mode(), non_neg_integer()) :: t()
  def new(active \\ :once, max_frame_size \\ @default_max_frame_size)
      when (active in [true, false, :once] or (is_integer(active) and active >= 0)) and
             is_integer(max_frame_size) and max_frame_size >= 0 do
    %__MODULE__{
      phase: :open,
      active: normalize_initial_active(active),
      socket_armed?: false,
      buffer: Buffer.new(:null, max_frame_size),
      queue: []
    }
  end

  @doc """
  Initializes socket pulling according to the starting `:active` mode.
  """
  @spec init(t()) :: {t(), [action()]}
  def init(%__MODULE__{phase: :open} = state) do
    flush(state, [])
  end

  def init(%__MODULE__{} = state), do: {state, []}

  @doc """
  Updates the `:active` delivery mode, draining any queued entries and arming
  the socket if credit remains and the stream is still `:open`.

  When a prior chunk ended in a framing error with valid entries remaining in
  `queue` (`phase: {:draining, err}`), granting credit drains the queued prefix
  in FIFO order without re-arming the socket and emits `{:notify_error, err}`
  (transitioning to `:closed`) once the queue empties.

  Positive integer credit (`n > 0`) is additive when the machine is already in
  integer-counted mode (`k + n`), and sets credit to `n` when transitioning from
  `false`, `true`, or `:once` (matching `:inet.setopts/2`). Setting `active: 0`
  transitions to passive (`false`) and emits `:notify_passive`; `active: false`,
  `active: true`, and `active: :once` replace the current mode.
  """
  @spec set_active(t(), active_mode()) :: {:ok, t(), [action()]} | {:error, Error.t()}
  def set_active(%__MODULE__{phase: :closed}, _mode) do
    {:error, Error.new(:closed)}
  end

  def set_active(%__MODULE__{phase: :open} = state, 0) do
    {next_state, actions} = flush(%{state | active: false}, [:notify_passive])
    {:ok, next_state, actions}
  end

  def set_active(%__MODULE__{phase: :open, active: current} = state, mode)
      when mode in [true, false, :once] or (is_integer(mode) and mode > 0) do
    next_active = merge_active(current, mode)
    {next_state, actions} = flush(%{state | active: next_active}, [])
    {:ok, next_state, actions}
  end

  def set_active(%__MODULE__{phase: {:draining, err}} = state, 0) do
    {next_state, actions} = flush_draining(%{state | active: false}, err, [:notify_passive])
    {:ok, next_state, actions}
  end

  def set_active(%__MODULE__{phase: {:draining, err}, active: current} = state, mode)
      when mode in [true, false, :once] or (is_integer(mode) and mode > 0) do
    next_active = merge_active(current, mode)
    {next_state, actions} = flush_draining(%{state | active: next_active}, err, [])
    {:ok, next_state, actions}
  end

  def set_active(%__MODULE__{}, mode) do
    {:error, Error.new(:invalid_option, {:active, mode})}
  end

  @doc """
  Advances the `Syslog` state machine on transport events (`{:data, bin}`,
  `:closed`, `{:error, reason}`).

  If a `{:data, bin}` chunk yields valid prefix entries before a framing error
  and more valid entries remain than current credit allows, the machine emits
  `:close` immediately, clears the framing buffer, retains the remaining valid
  entries in `queue`, and enters `{:draining, err}` so subsequent `set_active/2`
  calls drain the prefix before `{:notify_error, err}` is emitted. When no
  valid entries remain undelivered (including `active: false` with zero valid
  prefix entries), `{:notify_error, err}` and `:close` are emitted immediately.
  Further transport events are ignored once draining or closed.
  """
  @spec step(t(), term()) :: {t(), [action()]}
  def step(%__MODULE__{phase: :closed} = state, _event), do: {state, []}
  def step(%__MODULE__{phase: {:draining, _err}} = state, _event), do: {state, []}

  def step(
        %__MODULE__{phase: :open, active: active, buffer: buffer, queue: queue} = state,
        {:data, chunk}
      )
      when is_binary(chunk) do
    disarmed = %{state | socket_armed?: false}

    case Buffer.feed(buffer, chunk) do
      {:ok, entries, next_buffer} ->
        next_queue = append_list(queue, entries)
        flush(%{disarmed | buffer: next_buffer, queue: next_queue}, [])

      {:error, entries, err} ->
        cleared_buffer = %{buffer | data: <<>>}
        next_queue = append_list(queue, entries)
        {next_active, remaining, drained_actions} = drain_entries(next_queue, active, [])

        case remaining do
          [] ->
            actions = :lists.reverse([:close, {:notify_error, err} | drained_actions])

            {%{disarmed | phase: :closed, active: next_active, buffer: cleared_buffer, queue: []},
             actions}

          _non_empty ->
            actions = :lists.reverse([:close | drained_actions])

            {%{
               disarmed
               | phase: {:draining, err},
                 active: next_active,
                 buffer: cleared_buffer,
                 queue: remaining
             }, actions}
        end
    end
  end

  def step(%__MODULE__{phase: :open} = state, :closed) do
    {%{state | phase: :closed, socket_armed?: false, queue: []}, [:notify_closed, :close]}
  end

  def step(%__MODULE__{phase: :open} = state, {:error, reason}) do
    err = Error.new(:transport_error, reason)
    {%{state | phase: :closed, socket_armed?: false, queue: []}, [{:notify_error, err}, :close]}
  end

  def step(%__MODULE__{} = state, _other), do: {state, []}

  # ---------------------------------------------------------------------------
  # Structurally recursive credit accounting & backpressure flush
  # ---------------------------------------------------------------------------

  defp normalize_initial_active(0), do: false
  defp normalize_initial_active(mode), do: mode

  defp merge_active(current, mode)
       when is_integer(current) and current > 0 and is_integer(mode) and mode > 0 do
    current + mode
  end

  defp merge_active(_current, mode), do: mode

  defp flush(
         %__MODULE__{active: active, queue: queue, socket_armed?: armed?} = state,
         rev_actions
       ) do
    {next_active, next_queue, drained_actions} = drain_entries(queue, active, rev_actions)

    if next_queue == [] and not armed? and has_credit?(next_active) do
      next_state = %{state | active: next_active, queue: [], socket_armed?: true}
      {next_state, :lists.reverse([:pull_socket | drained_actions])}
    else
      next_state = %{state | active: next_active, queue: next_queue}
      {next_state, :lists.reverse(drained_actions)}
    end
  end

  defp flush_draining(%__MODULE__{active: active, queue: queue} = state, err, rev_actions) do
    {next_active, remaining, drained_actions} = drain_entries(queue, active, rev_actions)

    case remaining do
      [] ->
        actions = :lists.reverse([{:notify_error, err} | drained_actions])
        {%{state | phase: :closed, active: next_active, queue: []}, actions}

      _non_empty ->
        actions = :lists.reverse(drained_actions)
        {%{state | active: next_active, queue: remaining}, actions}
    end
  end

  defp drain_entries([entry | rest], true, rev_actions) do
    drain_entries(rest, true, [{:deliver, entry} | rev_actions])
  end

  defp drain_entries([entry | rest], :once, rev_actions) do
    {false, rest, [{:deliver, entry} | rev_actions]}
  end

  defp drain_entries([entry | rest], 1, rev_actions) do
    {false, rest, [:notify_passive, {:deliver, entry} | rev_actions]}
  end

  defp drain_entries([entry | rest], n, rev_actions) when is_integer(n) and n > 1 do
    drain_entries(rest, n - 1, [{:deliver, entry} | rev_actions])
  end

  defp drain_entries(queue, active, rev_actions) do
    {active, queue, rev_actions}
  end

  defp has_credit?(true), do: true
  defp has_credit?(:once), do: true
  defp has_credit?(n) when is_integer(n) and n > 0, do: true
  defp has_credit?(_), do: false

  defp append_list([], ys), do: ys
  defp append_list([h | t], ys), do: [h | append_list(t, ys)]
end
