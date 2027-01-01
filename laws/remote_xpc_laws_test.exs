defmodule Cordial.RemoteXPCLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Cordial.Error
  alias Cordial.Machine.RemoteXPC
  alias Cordial.Wire.{HTTP2, XPC}

  laws "Machine.RemoteXPC" do
    postlude "postlude/remote_xpc"

    termination_suffix &Cordial.Wire.HTTP2.drain/3, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.XPC.encode_value/3, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.XPC.encode_array/5, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.XPC.encode_dict/5, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.XPC.decode_value/3, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.XPC.decode_by_type/4, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.XPC.decode_array_field/3, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.XPC.decode_dict_field/3, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.XPC.decode_file_transfer/3, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.XPC.decode_array/5, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Wire.XPC.decode_dict/5, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Machine.RemoteXPC.process_frames/3, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Machine.RemoteXPC.drain_stream_xpc/3, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Machine.RemoteXPC.apply_peer_settings/2, ~LEAN"partial_fixpoint"
    termination_suffix &Cordial.Machine.RemoteXPC.chunk_data_frames/4, ~LEAN"partial_fixpoint"

    law server_first_settings_buffered_until_start(max_frame),
      requires: is_integer(max_frame) and max_frame >= 16_384 and max_frame <= 16_777_215,
      ensures:
        (
          {:ok, peer_settings} =
            HTTP2.encode_frame(HTTP2.settings_frame(max_frame_size: max_frame))

          {%RemoteXPC{phase: p1} = m1, idle_actions} =
            RemoteXPC.step(RemoteXPC.new(), {:data, peer_settings})

          {%RemoteXPC{phase: p2, peer_max_frame: pmf}, start_actions} =
            RemoteXPC.step(m1, {:start, nil})

          p1 === :idle and
            idle_actions === [] and
            p2 === :awaiting_reply and
            pmf === max_frame and
            case start_actions do
              [{:send, preface_wire}, {:send, init_wire}] ->
                is_binary(preface_wire) and is_binary(init_wire)

              _ ->
                false
            end
        ),
      proof: ~LEAN"""
      exact RemoteXPCProofs.server_first_settings_buffered_until_start max_frame requires
      """

    law start_then_settings_transitions_to_awaiting_reply(max_frame),
      requires: is_integer(max_frame) and max_frame >= 16_384 and max_frame <= 16_777_215,
      ensures:
        (
          {%RemoteXPC{phase: p1} = m1, actions1} = RemoteXPC.step(RemoteXPC.new(), {:start, nil})

          dup1 = RemoteXPC.step(m1, {:start, nil})

          {:ok, peer_settings} =
            HTTP2.encode_frame(HTTP2.settings_frame(max_frame_size: max_frame))

          {%RemoteXPC{phase: p2, peer_max_frame: pmf} = m2, actions2} =
            RemoteXPC.step(m1, {:data, peer_settings})

          dup2 = RemoteXPC.step(m2, {:start, nil})

          p1 === :awaiting_settings and
            match?([{:send, _}], actions1) and
            dup1 === {m1, [{:reply, {:error, Error.new(:invalid_state, :awaiting_settings)}}]} and
            p2 === :awaiting_reply and
            pmf === max_frame and
            match?([{:send, _}], actions2) and
            dup2 === {m2, [{:reply, {:error, Error.new(:invalid_state, :awaiting_reply)}}]}
        ),
      proof: ~LEAN"""
      exact RemoteXPCProofs.start_then_settings_transitions_to_awaiting_reply max_frame requires
      """

    law stream_isolation_preserves_stream1_across_stream3_control(frag1, ctrl_id, ctrl_flags),
      requires:
        is_binary(frag1) and byte_size(frag1) > 0 and byte_size(frag1) < 24 and
          is_integer(ctrl_id) and ctrl_id >= 0 and ctrl_id <= 0xFFFF_FFFF_FFFF_FFFF and
          is_integer(ctrl_flags) and ctrl_flags >= 0 and ctrl_flags <= 0xFFFF_FFFF,
      ensures:
        (
          m0 = %RemoteXPC{phase: :awaiting_reply}
          {:ok, s1_frame} = HTTP2.encode_frame(HTTP2.data_frame(1, frag1))
          {:ok, ctrl_xpc} = XPC.encode_message(nil, ctrl_id, ctrl_flags)
          {:ok, s3_frame} = HTTP2.encode_frame(HTTP2.data_frame(3, ctrl_xpc))

          {%RemoteXPC{phase: p1, xpc_buffer_1: b1a, xpc_buffer_3: b3a} = m1, a1} =
            RemoteXPC.step(m0, {:data, s1_frame})

          {%RemoteXPC{phase: p2, xpc_buffer_1: b1b, xpc_buffer_3: b3b}, a2} =
            RemoteXPC.step(m1, {:data, s3_frame})

          p1 === :awaiting_reply and
            a1 === [] and
            b1a === frag1 and
            b3a === <<>> and
            p2 === :awaiting_reply and
            a2 === [] and
            b1b === frag1 and
            b3b === <<>>
        ),
      proof: ~LEAN"""
      exact RemoteXPCProofs.stream_isolation_preserves_stream1_across_stream3_control frag1 ctrl_id ctrl_flags requires
      """

    law stream_isolation_independent_partial_buffers(frag1, frag3),
      requires:
        is_binary(frag1) and byte_size(frag1) > 0 and byte_size(frag1) < 24 and
          is_binary(frag3) and byte_size(frag3) > 0 and byte_size(frag3) < 24,
      ensures:
        (
          m0 = %RemoteXPC{phase: :awaiting_reply}
          {:ok, s1_frame} = HTTP2.encode_frame(HTTP2.data_frame(1, frag1))
          {:ok, s3_frame} = HTTP2.encode_frame(HTTP2.data_frame(3, frag3))

          {%RemoteXPC{phase: p1, xpc_buffer_1: b1a, xpc_buffer_3: b3a} = m1, a1} =
            RemoteXPC.step(m0, {:data, s1_frame})

          {%RemoteXPC{phase: p2, xpc_buffer_1: b1b, xpc_buffer_3: b3b}, a2} =
            RemoteXPC.step(m1, {:data, s3_frame})

          p1 === :awaiting_reply and
            a1 === [] and
            b1a === frag1 and
            b3a === <<>> and
            p2 === :awaiting_reply and
            a2 === [] and
            b1b === frag1 and
            b3b === frag3
        ),
      proof: ~LEAN"""
      exact RemoteXPCProofs.stream_isolation_independent_partial_buffers frag1 frag3 requires
      """

    law goaway_and_rst_stream_fail_and_close(phase, sid, last_stream_id, error_code),
      requires:
        phase in [:awaiting_settings, :awaiting_reply] and
          sid in [1, 3] and
          is_integer(last_stream_id) and last_stream_id >= 0 and last_stream_id <= 0x7FFF_FFFF and
          is_integer(error_code) and error_code >= 0 and error_code <= 0xFFFF_FFFF,
      ensures:
        (
          m0 = %RemoteXPC{phase: phase}
          closed = %RemoteXPC{phase: :closed}

          {:ok, goaway_wire} = HTTP2.encode_frame(HTTP2.goaway_frame(last_stream_id, error_code))
          {:ok, rst_wire} = HTTP2.encode_frame(HTTP2.rst_stream_frame(sid, error_code))
          {:ok, rst_other_wire} = HTTP2.encode_frame(HTTP2.rst_stream_frame(5, error_code))

          goaway_err =
            Error.new(
              :xpc_error,
              {:goaway,
               %{last_stream_id: last_stream_id, error_code: error_code, debug_data: <<>>}}
            )

          rst_err = Error.new(:xpc_error, {:rst_stream, sid, error_code})

          RemoteXPC.step(m0, {:data, goaway_wire}) ===
            {closed, [{:reply, {:error, goaway_err}}, :close]} and
            RemoteXPC.step(m0, {:data, rst_wire}) ===
              {closed, [{:reply, {:error, rst_err}}, :close]} and
            RemoteXPC.step(m0, {:data, rst_other_wire}) === {m0, []}
        ),
      proof: ~LEAN"""
      exact RemoteXPCProofs.goaway_and_rst_stream_fail_and_close phase sid last_stream_id error_code requires
      """

    law closed_and_transport_error_terminal_invariants(phase, reason, chunk),
      requires: phase in [:awaiting_settings, :awaiting_reply] and is_binary(chunk),
      ensures:
        (
          m0 = %RemoteXPC{phase: phase}
          closed = %RemoteXPC{phase: :closed}
          err = Error.new(:transport_error, reason)

          RemoteXPC.step(m0, :closed) ===
            {closed, [{:reply, {:error, Error.new(:closed)}}, :close]} and
            RemoteXPC.step(m0, {:error, err}) === {closed, [{:reply, {:error, err}}, :close]} and
            RemoteXPC.step(closed, :closed) === {closed, []} and
            RemoteXPC.step(closed, :timeout) === {closed, []} and
            RemoteXPC.step(closed, {:error, err}) === {closed, []} and
            RemoteXPC.step(closed, {:data, chunk}) === {closed, []} and
            RemoteXPC.step(closed, {:start, nil}) ===
              {closed, [{:reply, {:error, Error.new(:closed)}}]}
        ),
      proof: ~LEAN"""
      exact RemoteXPCProofs.closed_and_transport_error_terminal_invariants phase reason chunk requires
      """

    law timeout_behavior_across_phases(phase),
      requires: phase in [:awaiting_settings, :awaiting_reply],
      ensures:
        (
          idle = RemoteXPC.new()
          in_flight = %RemoteXPC{phase: phase}
          closed = %RemoteXPC{phase: :closed}

          RemoteXPC.step(idle, :timeout) === {idle, []} and
            RemoteXPC.step(closed, :timeout) === {closed, []} and
            RemoteXPC.step(in_flight, :timeout) ===
              {closed, [{:reply, {:error, Error.new(:timeout)}}, :close]}
        ),
      proof: ~LEAN"""
      exact RemoteXPCProofs.timeout_behavior_across_phases phase requires
      """

    law ping_acknowledgement_preserves_phase(phase, ping_data),
      requires:
        phase in [:awaiting_settings, :awaiting_reply] and
          is_binary(ping_data) and byte_size(ping_data) === 8,
      ensures:
        (
          m0 = %RemoteXPC{phase: phase}
          {:ok, ping_wire} = HTTP2.encode_frame(HTTP2.ping_frame(ping_data))
          {:ok, ping_ack_wire} = HTTP2.encode_frame(HTTP2.ping_ack_frame(ping_data))

          RemoteXPC.step(m0, {:data, ping_wire}) === {m0, [{:send, ping_ack_wire}]} and
            RemoteXPC.step(m0, {:data, ping_ack_wire}) === {m0, []}
        ),
      proof: ~LEAN"""
      exact RemoteXPCProofs.ping_acknowledgement_preserves_phase phase ping_data requires
      """
  end
end
