defmodule Cordial.MachineLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Cordial.{Device, Error}
  alias Cordial.Machine.{AFC, Backoff, DeviceRegistry, Lockdown, Syslog}
  alias Cordial.Wire.AFCFrame

  laws "Machine.DeviceRegistry" do
    postlude "postlude/device_registry"

    law attach_then_get(id, udid),
      requires: is_integer(id) and is_binary(udid),
      ensures:
        (
          dev = %Device{id: id, udid: udid, connection_type: :usb}
          reg = DeviceRegistry.attach(DeviceRegistry.new(), dev)
          DeviceRegistry.get(reg, id) === {:ok, dev}
        ),
      proof: ~LEAN"""
      exact DeviceRegistryProofs.attach_then_get id udid requires
      """

    law attach_then_detach(id, udid),
      requires: is_integer(id) and is_binary(udid),
      ensures:
        (
          dev = %Device{id: id, udid: udid, connection_type: :usb}
          reg = DeviceRegistry.attach(DeviceRegistry.new(), dev)
          {removed, reg2} = DeviceRegistry.detach(reg, id)
          removed === dev and DeviceRegistry.get(reg2, id) === :error
        ),
      proof: ~LEAN"""
      exact DeviceRegistryProofs.attach_then_detach id udid requires
      """
  end

  laws "Machine.Backoff" do
    postlude "postlude/backoff"
    termination_suffix &Cordial.Machine.Backoff.capped_base/3, ~LEAN"partial_fixpoint"

    law delay_within_bounds(initial_delay, max_delay, jitter_permille, attempt, sample_permille),
      requires:
        is_integer(initial_delay) and initial_delay > 0 and
          is_integer(max_delay) and max_delay >= initial_delay and
          is_integer(jitter_permille) and jitter_permille >= 0 and jitter_permille <= 1000 and
          is_integer(attempt) and attempt >= 0 and
          is_integer(sample_permille) and sample_permille >= 0 and sample_permille <= 1000,
      ensures:
        (
          state = %Backoff{
            initial_delay: initial_delay,
            max_delay: max_delay,
            jitter_permille: jitter_permille,
            max_attempts: :infinity,
            attempt: attempt
          }

          {:ok, delay, next_state} = Backoff.next_delay(state, sample_permille)

          is_integer(delay) and delay >= 0 and delay <= max_delay and
            next_state.attempt === attempt + 1
        ),
      proof: ~LEAN"""
      exact BackoffProofs.delay_within_bounds initial_delay max_delay jitter_permille attempt sample_permille requires
      """

    law max_attempts_exhausts_and_reset_recovers(
          initial_delay,
          max_delay,
          jitter_permille,
          max_attempts,
          sample_permille
        ),
        requires:
          is_integer(initial_delay) and initial_delay > 0 and
            is_integer(max_delay) and max_delay >= initial_delay and
            is_integer(jitter_permille) and jitter_permille >= 0 and jitter_permille <= 1000 and
            is_integer(max_attempts) and max_attempts > 0 and
            is_integer(sample_permille) and sample_permille >= 0 and sample_permille <= 1000,
        ensures:
          (
            at_limit = %Backoff{
              initial_delay: initial_delay,
              max_delay: max_delay,
              jitter_permille: jitter_permille,
              max_attempts: max_attempts,
              attempt: max_attempts
            }

            exhausted? = Backoff.next_delay(at_limit, sample_permille) === :exhausted
            reset_state = Backoff.reset(at_limit)
            {:ok, delay, after_reset} = Backoff.next_delay(reset_state, sample_permille)

            exhausted? and reset_state.attempt === 0 and delay >= 0 and delay <= max_delay and
              after_reset.attempt === 1
          ),
        proof: ~LEAN"""
        exact BackoffProofs.max_attempts_exhausts_and_reset_recovers initial_delay max_delay jitter_permille max_attempts sample_permille requires
        """

    law zero_jitter_first_steps_double_and_cap(initial_delay, max_delay, sample_permille),
      requires:
        is_integer(initial_delay) and initial_delay > 0 and
          is_integer(max_delay) and max_delay >= initial_delay and
          is_integer(sample_permille) and sample_permille >= 0 and sample_permille <= 1000,
      ensures:
        (
          s0 = %Backoff{
            initial_delay: initial_delay,
            max_delay: max_delay,
            jitter_permille: 0,
            max_attempts: :infinity,
            attempt: 0
          }

          {:ok, d0, s1} = Backoff.next_delay(s0, sample_permille)
          {:ok, d1, _s2} = Backoff.next_delay(s1, sample_permille)

          expected_d1 = if initial_delay * 2 >= max_delay, do: max_delay, else: initial_delay * 2
          d0 === initial_delay and d1 === expected_d1
        ),
      proof: ~LEAN"""
      exact BackoffProofs.zero_jitter_first_steps_double_and_cap initial_delay max_delay sample_permille requires
      """

    law retryable_classification(detail),
      ensures:
        Backoff.retryable?(Error.new(:closed, detail)) === true and
          Backoff.retryable?(Error.new(:transport_error, detail)) === true and
          Backoff.retryable?(Error.new(:timeout, detail)) === true and
          Backoff.retryable?(Error.new(:usbmux_error, detail)) === false and
          Backoff.retryable?(Error.new(:invalid_frame, detail)) === false and
          Backoff.retryable?(Error.new(:invalid_option, detail)) === false and
          Backoff.retryable?(Error.new(:invalid_state, detail)) === false,
      proof: ~LEAN"""
      exact BackoffProofs.retryable_classification detail
      """

    law downward_jitter_respects_spread(
          initial_delay,
          max_delay,
          jitter_permille,
          attempt,
          sample_permille
        ),
        requires:
          is_integer(initial_delay) and initial_delay > 0 and
            is_integer(max_delay) and max_delay >= initial_delay and
            is_integer(jitter_permille) and jitter_permille >= 0 and jitter_permille <= 1000 and
            is_integer(attempt) and attempt >= 0 and
            is_integer(sample_permille) and sample_permille >= 0 and sample_permille <= 1000,
        ensures:
          (
            state = %Backoff{
              initial_delay: initial_delay,
              max_delay: max_delay,
              jitter_permille: jitter_permille,
              max_attempts: :infinity,
              attempt: attempt
            }

            {:ok, delay, _next} = Backoff.next_delay(state, sample_permille)
            min_spread = div(initial_delay * jitter_permille, 1000)
            delay >= initial_delay - min_spread and delay <= max_delay
          ),
        proof: ~LEAN"""
        exact BackoffProofs.downward_jitter_respects_spread initial_delay max_delay jitter_permille attempt sample_permille requires
        """

    law unknown_reason_is_non_retryable(reason, detail),
      requires:
        is_atom(reason) and reason !== :closed and reason !== :transport_error and
          reason !== :timeout,
      ensures: Backoff.retryable?(Error.new(reason, detail)) === false,
      proof: ~LEAN"""
      exact BackoffProofs.unknown_reason_is_non_retryable reason detail requires
      """
  end

  laws "Machine.Lockdown" do
    postlude "postlude/lockdown"

    law unauthenticated_requests_never_send(service),
      requires: is_binary(service),
      ensures:
        (
          m = Lockdown.new()
          rejected = [{:reply, {:error, Error.new(:not_authenticated)}}]

          Lockdown.step(m, {:request, {:start_service, service}}) === {m, rejected} and
            Lockdown.step(m, {:request, :stop_session}) === {m, rejected}
        ),
      proof: ~LEAN"""
      exact LockdownProofs.unauthenticated_requests_never_send service requires
      """

    law start_service_port_range(port),
      requires: is_integer(port),
      ensures:
        (
          active = %Lockdown{phase: :session_active, session_id: "sid"}
          {pending, _} = Lockdown.step(active, {:request, {:start_service, "svc"}})
          {next, actions} = Lockdown.step(pending, {:frame, %{"Port" => port}})

          result =
            if port >= 1 and port <= 65_535 do
              {:ok, %{port: port, ssl?: false}}
            else
              {:error, Error.new(:invalid_frame, :unexpected_lockdown_response)}
            end

          next === active and actions === [{:reply, result}]
        ),
      proof: ~LEAN"""
      exact LockdownProofs.start_service_port_range port requires
      """

    law ssl_upgrade_blocks_cleartext_sends(host_id, buid, pair_record, sid, service),
      requires: is_binary(sid),
      ensures:
        (
          {m1, _} =
            Lockdown.step(
              Lockdown.new(),
              {:request, {:start_session, host_id, buid, pair_record}}
            )

          {m2, actions2} =
            Lockdown.step(m1, {:frame, %{"SessionID" => sid, "EnableSessionSSL" => true}})

          {m3, actions3} = Lockdown.step(m2, {:request, {:start_service, service}})

          m2.phase === :upgrading_tls and
            actions2 === [{:upgrade_tls, pair_record}] and
            m3 === m2 and
            actions3 === [{:reply, {:error, Error.new(:invalid_state, :busy)}}]
        ),
      proof: ~LEAN"""
      exact LockdownProofs.ssl_upgrade_blocks_cleartext_sends host_id buid pair_record sid service requires
      """

    law tls_failure_fails_the_request_and_closes(host_id, buid, pair_record, sid, reason),
      requires: is_binary(sid),
      ensures:
        (
          {m1, _} =
            Lockdown.step(
              Lockdown.new(),
              {:request, {:start_session, host_id, buid, pair_record}}
            )

          {m2, _} =
            Lockdown.step(m1, {:frame, %{"SessionID" => sid, "EnableSessionSSL" => true}})

          {m3, actions3} = Lockdown.step(m2, {:tls_failed, reason})

          m3 === %Lockdown{phase: :closed} and
            actions3 === [{:reply, {:error, Error.new(:tls_failed, reason)}}, :close]
        ),
      proof: ~LEAN"""
      exact LockdownProofs.tls_failure_fails_the_request_and_closes host_id buid pair_record sid reason requires
      """

    law rejected_start_session_stays_usable(host_id, buid, pair_record, err),
      ensures:
        (
          {m1, _} =
            Lockdown.step(
              Lockdown.new(),
              {:request, {:start_session, host_id, buid, pair_record}}
            )

          Lockdown.step(m1, {:frame, %{"Error" => err}}) ===
            {Lockdown.new(), [{:reply, {:error, Error.new(:lockdown_error, err)}}]}
        ),
      proof: ~LEAN"""
      exact LockdownProofs.rejected_start_session_stays_usable host_id buid pair_record err
      """

    law stop_session_sends_exact_session_id(sid),
      requires: is_binary(sid),
      ensures:
        (
          m = %Lockdown{phase: :session_active, session_id: sid, ssl_enabled?: true}
          {m2, actions} = Lockdown.step(m, {:request, :stop_session})

          case actions do
            [{:send, %{"Request" => "StopSession", "SessionID" => ^sid}}] ->
              m2.phase === :stopping and m2.pending === :stop_session

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact LockdownProofs.stop_session_sends_exact_session_id sid requires
      """

    law stop_session_reply_always_closes(sid, ssl, err),
      requires: is_binary(sid),
      ensures:
        (
          m = %Lockdown{phase: :session_active, session_id: sid, ssl_enabled?: ssl}
          {stopping, _} = Lockdown.step(m, {:request, :stop_session})
          closed = %Lockdown{phase: :closed}

          Lockdown.step(stopping, {:frame, %{}}) === {closed, [{:reply, :ok}, :close]} and
            Lockdown.step(stopping, {:frame, %{"Error" => err}}) ===
              {closed, [{:reply, {:error, Error.new(:lockdown_error, err)}}, :close]}
        ),
      proof: ~LEAN"""
      exact LockdownProofs.stop_session_reply_always_closes sid ssl err requires
      """

    law timeout_in_flight_closes(sid, ssl),
      ensures:
        (
          idle = %Lockdown{phase: :session_active, session_id: sid, ssl_enabled?: ssl}
          {querying, _} = Lockdown.step(idle, {:request, :query_type})

          Lockdown.step(idle, :timeout) === {idle, []} and
            Lockdown.step(querying, :timeout) ===
              {%Lockdown{phase: :closed}, [{:reply, {:error, Error.new(:timeout)}}, :close]}
        ),
      proof: ~LEAN"""
      exact LockdownProofs.timeout_in_flight_closes sid ssl
      """
  end

  laws "Machine.Syslog" do
    postlude "postlude/syslog"
    termination_suffix &Cordial.Wire.Buffer.drain/4, ~LEAN"partial_fixpoint"

    cutoff Cordial.Wire.MuxFrame
    cutoff Cordial.Wire.LengthFrame
    cutoff Cordial.Wire.AFCFrame

    law passive_mode_never_pulls_socket(entry),
      requires: is_binary(entry),
      ensures:
        (
          m = %{Syslog.new(:once) | queue: [entry], socket_armed?: false}
          {:ok, m2, actions} = Syslog.set_active(m, false)
          m2.active === false and m2.socket_armed? === false and actions === []
        ),
      proof: ~LEAN"""
      exact SyslogProofs.passive_mode_never_pulls_socket entry requires
      """

    law once_mode_delivers_single_entry_and_stops_pulling(e1, e2),
      requires: is_binary(e1) and is_binary(e2),
      ensures:
        (
          m = %{Syslog.new(false) | queue: [e1, e2], socket_armed?: false}
          {:ok, m2, actions} = Syslog.set_active(m, :once)

          actions === [{:deliver, e1}] and
            m2.active === false and
            m2.socket_armed? === false and
            m2.queue === [e2]
        ),
      proof: ~LEAN"""
      exact SyslogProofs.once_mode_delivers_single_entry_and_stops_pulling e1 e2 requires
      """

    law integer_credit_emits_passive_on_exhaustion(e1, e2, e3),
      requires: is_binary(e1) and is_binary(e2) and is_binary(e3),
      ensures:
        (
          m = %{Syslog.new(false) | queue: [e1, e2, e3], socket_armed?: false}
          {:ok, m2, actions} = Syslog.set_active(m, 2)

          actions === [{:deliver, e1}, {:deliver, e2}, :notify_passive] and
            m2.active === false and
            m2.socket_armed? === false and
            m2.queue === [e3]
        ),
      proof: ~LEAN"""
      exact SyslogProofs.integer_credit_emits_passive_on_exhaustion e1 e2 e3 requires
      """

    law integer_credit_adds_to_existing_credit(k, n),
      requires: is_integer(k) and k > 0 and is_integer(n) and n > 0,
      ensures:
        (
          {m1, _} = Syslog.init(Syslog.new(k))
          {:ok, m2, actions} = Syslog.set_active(m1, n)
          m2.active === k + n and m2.socket_armed? === true and actions === []
        ),
      proof: ~LEAN"""
      exact SyslogProofs.integer_credit_adds_to_existing_credit k n requires
      """

    law integer_credit_replaces_once_mode(n),
      requires: is_integer(n) and n > 0,
      ensures:
        (
          {m1, _} = Syslog.init(Syslog.new(:once))
          {:ok, m2, actions} = Syslog.set_active(m1, n)
          m2.active === n and m2.socket_armed? === true and actions === []
        ),
      proof: ~LEAN"""
      exact SyslogProofs.integer_credit_replaces_once_mode n requires
      """

    law deferred_framing_error_preserves_prefix_and_drains_fifo(e1, e2),
      requires:
        is_binary(e1) and byte_size(e1) === 1 and e1 !== <<0>> and
          is_binary(e2) and byte_size(e2) === 1 and e2 !== <<0>>,
      ensures:
        (
          err = Error.new(:invalid_frame, :frame_too_large)
          {m0, [:pull_socket]} = Syslog.init(Syslog.new(:once, 1))
          {m1, a1} = Syslog.step(m0, {:data, <<e1::binary, 0, e2::binary, 0, 1, 2, 0>>})
          {:ok, m2, a2} = Syslog.set_active(m1, :once)

          a1 === [{:deliver, e1}, :close] and
            m1.phase === {:draining, err} and
            m1.active === false and
            m1.socket_armed? === false and
            m1.queue === [e2] and
            a2 === [{:deliver, e2}, {:notify_error, err}] and
            m2.phase === :closed and
            m2.active === false and
            m2.socket_armed? === false and
            m2.queue === []
        ),
      proof: ~LEAN"""
      exact SyslogProofs.deferred_framing_error_preserves_prefix_and_drains_fifo e1 e2 requires
      """

    law draining_set_active_never_pulls_socket_and_delivers_fifo(e1, e2, err),
      requires: is_binary(e1) and is_binary(e2),
      ensures:
        (
          m = %{
            Syslog.new(false)
            | phase: {:draining, err},
              queue: [e1, e2],
              socket_armed?: false
          }

          {:ok, m_passive, a_passive} = Syslog.set_active(m, false)
          {:ok, m1, a1} = Syslog.set_active(m, :once)
          {:ok, m2, a2} = Syslog.set_active(m1, :once)

          a_passive === [] and
            m_passive === m and
            a1 === [{:deliver, e1}] and
            m1.phase === {:draining, err} and
            m1.active === false and
            m1.socket_armed? === false and
            m1.queue === [e2] and
            a2 === [{:deliver, e2}, {:notify_error, err}] and
            m2.phase === :closed and
            m2.active === false and
            m2.socket_armed? === false and
            m2.queue === []
        ),
      proof: ~LEAN"""
      exact SyslogProofs.draining_set_active_never_pulls_socket_and_delivers_fifo e1 e2 err requires
      """
  end

  laws "Machine.AFC" do
    postlude "postlude/afc"
    termination_suffix &Cordial.Wire.AFCFrame.do_decode_null_strings/2, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.AFCFrame.find_null/2, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.AFCFrame.pair_tokens/2, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Machine.AFC.strip_dot_entries/2, ~LEAN"partial_fixpoint"

    law afc_packet_num_mismatch_closes(expected_num, got_num, path),
      requires:
        is_integer(expected_num) and expected_num >= 0 and
          expected_num <= 0xFFFF_FFFF_FFFF_FFFF and
          is_integer(got_num) and got_num >= 0 and
          got_num <= 0xFFFF_FFFF_FFFF_FFFF and
          expected_num !== got_num and
          is_binary(path),
      ensures:
        (
          {m1, _} = AFC.step(AFC.new(), {:request, expected_num, {:read_dir, path}})

          reply = %AFCFrame{
            operation: AFCFrame.op_data(),
            packet_num: got_num,
            header_payload: <<>>,
            data_payload: <<>>
          }

          {m2, actions} = AFC.step(m1, {:frame, reply})

          m2 === %AFC{phase: :closed, pending: nil} and
            actions === [
              {:reply,
               {:error, Error.new(:invalid_frame, {:packet_num_mismatch, expected_num, got_num})}},
              :close
            ]
        ),
      proof: ~LEAN"""
      exact AFCProofs.afc_packet_num_mismatch_closes expected_num got_num path requires
      """

    law afc_status_error_leaves_channel_open(packet_num, code, path),
      requires:
        is_integer(packet_num) and packet_num >= 0 and
          packet_num <= 0xFFFF_FFFF_FFFF_FFFF and
          is_integer(code) and code > 0 and
          code <= 0xFFFF_FFFF_FFFF_FFFF and
          is_binary(path),
      ensures:
        (
          {m1, _} = AFC.step(AFC.new(), {:request, packet_num, {:file_info, path}})

          reply = %AFCFrame{
            operation: AFCFrame.op_status(),
            packet_num: packet_num,
            header_payload: <<code::unsigned-little-64>>,
            data_payload: <<>>
          }

          {m2, actions} = AFC.step(m1, {:frame, reply})

          m2 === AFC.new() and
            actions === [{:reply, {:error, Error.new(:afc_error, AFCFrame.status_reason(code))}}]
        ),
      proof: ~LEAN"""
      exact AFCProofs.afc_status_error_leaves_channel_open packet_num code path requires
      """

    law afc_timeout_in_flight_closes(packet_num, path),
      requires:
        is_integer(packet_num) and packet_num >= 0 and
          packet_num <= 0xFFFF_FFFF_FFFF_FFFF and
          is_binary(path),
      ensures:
        (
          idle = AFC.new()
          {pending, _} = AFC.step(idle, {:request, packet_num, {:read_dir, path}})

          AFC.step(idle, :timeout) === {idle, []} and
            AFC.step(pending, :timeout) ===
              {%AFC{phase: :closed, pending: nil},
               [{:reply, {:error, Error.new(:timeout)}}, :close]}
        ),
      proof: ~LEAN"""
      exact AFCProofs.afc_timeout_in_flight_closes packet_num path requires
      """

    law afc_closed_rejects_requests_without_sending(packet_num, path),
      requires:
        is_integer(packet_num) and packet_num >= 0 and
          packet_num <= 0xFFFF_FFFF_FFFF_FFFF and
          is_binary(path),
      ensures:
        (
          closed = %AFC{phase: :closed, pending: nil}
          rejected = [{:reply, {:error, Error.new(:closed)}}]

          AFC.step(closed, {:request, packet_num, {:read_dir, path}}) === {closed, rejected} and
            AFC.step(closed, {:request, packet_num, {:file_info, path}}) === {closed, rejected} and
            AFC.step(closed, {:request, packet_num, {:file_open_ro, path}}) === {closed, rejected} and
            AFC.step(closed, {:request, packet_num, {:file_read, 1, 64}}) === {closed, rejected} and
            AFC.step(closed, {:request, packet_num, {:file_close, 1}}) === {closed, rejected}
        ),
      proof: ~LEAN"""
      exact AFCProofs.afc_closed_rejects_requests_without_sending packet_num path requires
      """
  end
end
