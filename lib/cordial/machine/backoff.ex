defmodule Cordial.Machine.Backoff do
  @moduledoc """
  Pure state machine for capped exponential backoff with downward proportional
  jitter and error retryability classification.

  Base delays double iteratively starting from `:initial_delay` and stop at
  `:max_delay` so arbitrarily large attempt counts never overflow. Jitter uses
  integer permille (`0..1000`) downward from the base delay:

      spread = div(base * jitter_permille, 1000)
      delay = base - spread + div(spread * sample_permille, 1000)

  guaranteeing that every effective delay stays within `0..max_delay`
  (inclusive).
  """

  alias Cordial.Error

  @default_initial_delay 200
  @default_max_delay 10_000
  @default_jitter_permille 250
  @default_max_attempts :infinity
  # Maximum delay accepted by OTP's `Process.send_after/3` (2^32 - 1 ms).
  @max_timer_ms 0xFFFF_FFFF

  @type max_attempts :: pos_integer() | :infinity

  @type t :: %__MODULE__{
          initial_delay: pos_integer(),
          max_delay: pos_integer(),
          jitter_permille: non_neg_integer(),
          max_attempts: max_attempts(),
          attempt: non_neg_integer()
        }

  defstruct initial_delay: @default_initial_delay,
            max_delay: @default_max_delay,
            jitter_permille: @default_jitter_permille,
            max_attempts: @default_max_attempts,
            attempt: 0

  defguardp is_permille(n) when is_integer(n) and n >= 0 and n <= 1000

  defguardp is_delay_range(init, max)
            when is_integer(init) and init > 0 and is_integer(max) and max >= init

  @doc false
  @spec defaults() :: keyword()
  def defaults do
    [
      initial_delay: @default_initial_delay,
      max_delay: @default_max_delay,
      jitter_permille: @default_jitter_permille,
      max_attempts: @default_max_attempts
    ]
  end

  @doc false
  @spec max_timer_ms() :: pos_integer()
  def max_timer_ms, do: @max_timer_ms

  @doc """
  Creates a new backoff state from keyword options.

  ## Options

    * `:initial_delay` — positive integer milliseconds (`1..4_294_967_295`)
      for the first retry before jitter (default `200`).
    * `:max_delay` — positive integer milliseconds ceiling
      (`initial_delay..4_294_967_295`, default `10_000`).
    * `:jitter_permille` — integer in `0..1000` specifying downward
      proportional jitter in permille (default `250`, i.e. 25%).
    * `:max_attempts` — positive integer or `:infinity` (default `:infinity`).
  """
  @spec new(keyword()) :: {:ok, t()} | {:error, Error.t()}
  def new(opts \\ [])

  def new(opts) when is_list(opts) do
    initial_delay = get_opt(opts, :initial_delay, @default_initial_delay)
    max_delay = get_opt(opts, :max_delay, @default_max_delay)
    jitter_permille = get_opt(opts, :jitter_permille, @default_jitter_permille)
    max_attempts = get_opt(opts, :max_attempts, @default_max_attempts)

    with :ok <- validate_initial_delay(initial_delay),
         :ok <- validate_max_delay(max_delay, initial_delay),
         :ok <- validate_jitter_permille(jitter_permille),
         :ok <- validate_max_attempts(max_attempts) do
      {:ok,
       %__MODULE__{
         initial_delay: initial_delay,
         max_delay: max_delay,
         jitter_permille: jitter_permille,
         max_attempts: max_attempts,
         attempt: 0
       }}
    end
  end

  def new(invalid) do
    {:error, Error.new(:invalid_option, {:backoff, invalid})}
  end

  @doc """
  Computes the next retry delay in milliseconds using downward proportional
  jitter driven by `sample_permille` (`0..1000`), advancing the attempt counter.

  Returns `{:ok, delay_ms, next_state}` while attempts remain, or `:exhausted`
  when `attempt >= max_attempts`.
  """
  @spec next_delay(t(), non_neg_integer()) :: {:ok, non_neg_integer(), t()} | :exhausted
  def next_delay(
        %__MODULE__{
          initial_delay: initial_delay,
          max_delay: max_delay,
          jitter_permille: jitter_permille,
          max_attempts: max_attempts,
          attempt: attempt
        } = state,
        sample_permille
      )
      when is_delay_range(initial_delay, max_delay) and
             is_permille(jitter_permille) and
             is_integer(attempt) and attempt >= 0 and
             is_permille(sample_permille) do
    if exhausted?(attempt, max_attempts) do
      :exhausted
    else
      base = capped_base(initial_delay, max_delay, attempt)
      spread = div(base * jitter_permille, 1000)
      delay = base - spread + div(spread * sample_permille, 1000)
      {:ok, delay, %{state | attempt: attempt + 1}}
    end
  end

  @doc """
  Resets the retry attempt counter to `0` after a successful reconnection.
  """
  @spec reset(t()) :: t()
  def reset(%__MODULE__{} = state), do: %{state | attempt: 0}

  @doc """
  Returns `true` if `error` represents a transient connectivity outage that
  should be retried, or `false` for terminal protocol or configuration errors.

  `:closed`, `:transport_error`, and `:timeout` are retryable. All other
  reasons (such as `:usbmux_error`, `:invalid_frame`, `:invalid_option`, and
  `:invalid_state`) are non-retryable.
  """
  @spec retryable?(Error.t()) :: boolean()
  def retryable?(%Error{reason: :closed}), do: true
  def retryable?(%Error{reason: :transport_error}), do: true
  def retryable?(%Error{reason: :timeout}), do: true
  def retryable?(%Error{}), do: false

  defp exhausted?(_attempt, :infinity), do: false

  defp exhausted?(attempt, max_attempts) when is_integer(max_attempts),
    do: attempt >= max_attempts

  defp capped_base(current, max_delay, _remaining) when current >= max_delay, do: max_delay
  defp capped_base(current, _max_delay, 0), do: current

  defp capped_base(current, max_delay, remaining) do
    next = current * 2

    if next >= max_delay do
      max_delay
    else
      capped_base(next, max_delay, remaining - 1)
    end
  end

  defp validate_initial_delay(val)
       when is_integer(val) and val > 0 and val <= @max_timer_ms,
       do: :ok

  defp validate_initial_delay(val),
    do: {:error, Error.new(:invalid_option, {:initial_delay, val})}

  defp validate_max_delay(val, init)
       when is_integer(val) and val >= init and val <= @max_timer_ms,
       do: :ok

  defp validate_max_delay(val, _init),
    do: {:error, Error.new(:invalid_option, {:max_delay, val})}

  defp validate_jitter_permille(val) when is_permille(val), do: :ok

  defp validate_jitter_permille(val),
    do: {:error, Error.new(:invalid_option, {:jitter_permille, val})}

  defp validate_max_attempts(:infinity), do: :ok
  defp validate_max_attempts(val) when is_integer(val) and val > 0, do: :ok
  defp validate_max_attempts(val), do: {:error, Error.new(:invalid_option, {:max_attempts, val})}

  defp get_opt([], _key, default), do: default
  defp get_opt([{key, val} | _rest], key, _default), do: val
  defp get_opt([{_other, _val} | rest], key, default), do: get_opt(rest, key, default)
  defp get_opt(_improper, _key, default), do: default
end
