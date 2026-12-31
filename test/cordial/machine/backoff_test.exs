defmodule Cordial.Machine.BackoffTest do
  use ExUnit.Case, async: true

  alias Cordial.Error
  alias Cordial.Machine.Backoff

  describe "new/1" do
    test "uses sensible defaults" do
      assert {:ok,
              %Backoff{
                initial_delay: 200,
                max_delay: 10_000,
                jitter_permille: 250,
                max_attempts: :infinity,
                attempt: 0
              }} = Backoff.new()
    end

    test "validates option bounds and relationships" do
      assert {:ok,
              %Backoff{initial_delay: 50, max_delay: 50, jitter_permille: 0, max_attempts: 3}} =
               Backoff.new(initial_delay: 50, max_delay: 50, jitter_permille: 0, max_attempts: 3)

      assert {:error, %Error{reason: :invalid_option, detail: {:initial_delay, 0}}} =
               Backoff.new(initial_delay: 0)

      assert {:error, %Error{reason: :invalid_option, detail: {:initial_delay, -10}}} =
               Backoff.new(initial_delay: -10)

      assert {:error, %Error{reason: :invalid_option, detail: {:initial_delay, 0x1_0000_0000}}} =
               Backoff.new(initial_delay: 0x1_0000_0000)

      assert {:error, %Error{reason: :invalid_option, detail: {:max_delay, 100}}} =
               Backoff.new(initial_delay: 200, max_delay: 100)

      assert {:error, %Error{reason: :invalid_option, detail: {:max_delay, 0x1_0000_0000}}} =
               Backoff.new(max_delay: 0x1_0000_0000)

      assert {:error, %Error{reason: :invalid_option, detail: {:jitter_permille, -1}}} =
               Backoff.new(jitter_permille: -1)

      assert {:error, %Error{reason: :invalid_option, detail: {:jitter_permille, 1001}}} =
               Backoff.new(jitter_permille: 1001)

      assert {:error, %Error{reason: :invalid_option, detail: {:max_attempts, 0}}} =
               Backoff.new(max_attempts: 0)

      assert {:error, %Error{reason: :invalid_option, detail: {:max_attempts, false}}} =
               Backoff.new(max_attempts: false)

      assert {:error, %Error{reason: :invalid_option, detail: {:backoff, :bad}}} =
               Backoff.new(:bad)
    end
  end

  describe "next_delay/2 and reset/1" do
    test "doubles iteratively up to max_delay without jitter" do
      {:ok, state} = Backoff.new(initial_delay: 100, max_delay: 650, jitter_permille: 0)

      {delays, final} =
        Enum.map_reduce(1..6, state, fn _i, acc ->
          assert {:ok, delay, next} = Backoff.next_delay(acc, 500)
          {delay, next}
        end)

      assert delays == [100, 200, 400, 650, 650, 650]
      assert final.attempt == 6

      reset_state = Backoff.reset(final)
      assert reset_state.attempt == 0
      assert {:ok, 100, %Backoff{attempt: 1}} = Backoff.next_delay(reset_state, 500)
    end

    test "applies downward proportional jitter strictly within [0, max_delay]" do
      {:ok, state} = Backoff.new(initial_delay: 1_000, max_delay: 4_000, jitter_permille: 250)

      # At attempt 0, base = 1000, spread = 250 -> [750, 1000]
      assert {:ok, 750, _} = Backoff.next_delay(state, 0)
      assert {:ok, 875, _} = Backoff.next_delay(state, 500)
      assert {:ok, 1_000, _} = Backoff.next_delay(state, 1_000)

      # Full downward jitter (1000 permille) stays in [0, base]
      {:ok, full_jitter} =
        Backoff.new(initial_delay: 1_000, max_delay: 4_000, jitter_permille: 1_000)

      assert {:ok, 0, _} = Backoff.next_delay(full_jitter, 0)
      assert {:ok, 500, _} = Backoff.next_delay(full_jitter, 500)
      assert {:ok, 1_000, _} = Backoff.next_delay(full_jitter, 1_000)
    end

    test "does not overflow on very large attempt counts" do
      {:ok, state} = Backoff.new(initial_delay: 200, max_delay: 10_000, jitter_permille: 250)
      huge = %{state | attempt: 1_000_000_000}

      assert {:ok, 10_000, %Backoff{attempt: 1_000_000_001}} = Backoff.next_delay(huge, 1_000)
      assert {:ok, 7_500, %Backoff{attempt: 1_000_000_001}} = Backoff.next_delay(huge, 0)
    end

    test "tracks finite max_attempts and resets cleanly" do
      {:ok, s0} =
        Backoff.new(initial_delay: 50, max_delay: 500, jitter_permille: 0, max_attempts: 2)

      assert {:ok, 50, s1} = Backoff.next_delay(s0, 0)
      assert {:ok, 100, s2} = Backoff.next_delay(s1, 0)
      assert :exhausted == Backoff.next_delay(s2, 0)

      s_reset = Backoff.reset(s2)
      assert {:ok, 50, _} = Backoff.next_delay(s_reset, 0)
    end
  end

  describe "retryable?/1" do
    test "classifies transient connectivity errors as retryable and protocol errors as terminal" do
      for reason <- [:closed, :transport_error, :timeout] do
        assert Backoff.retryable?(Error.new(reason))
        assert Backoff.retryable?(Error.new(reason, :detail))
      end

      for reason <- [
            :usbmux_error,
            :invalid_frame,
            :invalid_option,
            :invalid_state,
            :disconnected,
            :reconnect_exhausted,
            :lockdown_error
          ] do
        refute Backoff.retryable?(Error.new(reason))
        refute Backoff.retryable?(Error.new(reason, :detail))
      end
    end
  end
end
