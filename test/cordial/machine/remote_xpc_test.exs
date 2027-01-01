defmodule Cordial.Machine.RemoteXPCTest do
  use ExUnit.Case, async: true

  alias Cordial.Error
  alias Cordial.Machine.RemoteXPC
  alias Cordial.Wire.{HTTP2, XPC}

  defp client_handshake do
    %{
      "MessageType" => "Handshake",
      "MessagingProtocolVersion" => {:unsigned, 7},
      "UUID" => {:uuid, <<1::128>>},
      "Properties" => %{
        "RemoteXPCVersionFlags" => {:unsigned, 0x0100_0000_0000_0006},
        "SensitivePropertiesVisible" => true
      },
      "Services" => %{}
    }
  end

  defp sample_peer_info do
    %{
      "MessageType" => "Handshake",
      "Properties" => %{"UniqueDeviceID" => "00008120-TEST"},
      "Services" => %{
        "com.apple.coredevice.appservice" => %{
          "Port" => "56004",
          "Properties" => %{"UsesRemoteXPC" => true, "ServiceVersion" => 1}
        }
      }
    }
  end

  defp advance_to_awaiting_reply(client_dict \\ client_handshake()) do
    m0 = RemoteXPC.new()
    {m1, [{:send, preface_wire}]} = RemoteXPC.step(m0, {:start, client_dict})

    peer_settings =
      HTTP2.settings_frame(max_frame_size: 16_384, initial_window_size: 1_048_576)
      |> HTTP2.encode_frame!()

    {m2, [{:send, init_wire}]} = RemoteXPC.step(m1, {:data, peer_settings})
    {m2, preface_wire, init_wire}
  end

  describe "HTTP/2 + RemoteXPC discovery handshake" do
    test "completes full handshake across fragmented chunks with PING and control messages" do
      {m2, preface_wire, init_wire} = advance_to_awaiting_reply()
      assert m2.phase == :awaiting_reply

      preface = HTTP2.preface()
      assert <<^preface::binary, rest::binary>> = preface_wire
      assert {:ok, [settings, win_update], <<>>} = HTTP2.feed(<<>>, rest)
      assert settings.type == :settings
      assert win_update.type == :window_update
      assert win_update.stream_id == 0

      assert {:ok, frames, <<>>} = HTTP2.feed(<<>>, init_wire)
      assert [ack, h1, d1_empty, d1_flags, h3, d3_init | client_data_frames] = frames
      assert ack.type == :settings and HTTP2.ack?(ack)
      assert h1.type == :headers and h1.stream_id == 1
      assert d1_empty.type == :data and d1_empty.stream_id == 1

      assert {:ok, %{id: 0, flags: 0x0000_0001, body: %{}}, <<>>} =
               XPC.take_message(d1_empty.payload)

      assert d1_flags.type == :data and d1_flags.stream_id == 1

      assert {:ok, %{id: 0, flags: 0x0000_0201, body: nil}, <<>>} =
               XPC.take_message(d1_flags.payload)

      assert h3.type == :headers and h3.stream_id == 3
      assert d3_init.type == :data and d3_init.stream_id == 3

      assert {:ok, %{id: 0, flags: 0x0040_0001, body: nil}, <<>>} =
               XPC.take_message(d3_init.payload)

      client_payload = Enum.map_join(client_data_frames, & &1.payload)

      assert {:ok, %{id: 1, flags: 0x0000_0101, body: sent_handshake}, <<>>} =
               XPC.take_message(client_payload)

      assert sent_handshake == client_handshake()

      # Peer sends PING, interleaved control messages, and fragmented peer-info dict.
      ping = HTTP2.encode_frame!(HTTP2.ping_frame(<<9::64>>))
      {:ok, ctrl_nil} = XPC.encode_message(nil, 0, [])
      {:ok, ctrl_empty} = XPC.encode_message(%{}, 0, [])

      peer_info = sample_peer_info()
      {:ok, info_xpc} = XPC.encode_message(peer_info, 1, [])
      <<part_a::binary-size(20), part_b::binary>> = info_xpc

      peer_wire =
        <<ping::binary, HTTP2.encode_frame!(HTTP2.data_frame(1, ctrl_nil))::binary,
          HTTP2.encode_frame!(HTTP2.data_frame(3, ctrl_empty))::binary,
          HTTP2.encode_frame!(HTTP2.data_frame(1, part_a))::binary,
          HTTP2.encode_frame!(HTTP2.data_frame(1, part_b))::binary>>

      {m3, actions} = RemoteXPC.step(m2, {:data, peer_wire})
      assert m3.phase == :closed

      assert [{:send, ping_ack_wire}, {:reply, {:ok, ^peer_info}}, :close] = actions
      assert {:ok, [ping_ack], <<>>} = HTTP2.feed(<<>>, ping_ack_wire)
      assert ping_ack.type == :ping and HTTP2.ack?(ping_ack) and ping_ack.payload == <<9::64>>
    end

    test "buffers server-first SETTINGS in :idle and emits client preface strictly first" do
      peer_settings = HTTP2.encode_frame!(HTTP2.settings_frame(max_frame_size: 16_384))

      {m1, idle_actions} = RemoteXPC.step(RemoteXPC.new(), {:data, peer_settings})
      assert m1.phase == :idle
      assert idle_actions == []

      {m2, actions} = RemoteXPC.step(m1, {:start, client_handshake()})
      assert m2.phase == :awaiting_reply
      assert [{:send, preface_wire}, {:send, init_wire}] = actions
      assert String.starts_with?(preface_wire, HTTP2.preface())

      assert {:ok, [ack | _rest], <<>>} = HTTP2.feed(<<>>, init_wire)
      assert ack.type == :settings and HTTP2.ack?(ack)
    end

    test "acknowledges subsequent peer SETTINGS without re-sending XPC channel init" do
      {m2, _preface, _init} = advance_to_awaiting_reply(nil)
      second_settings = HTTP2.encode_frame!(HTTP2.settings_frame(max_frame_size: 32_768))

      {m3, [{:send, ack_wire}]} = RemoteXPC.step(m2, {:data, second_settings})
      assert m3.phase == :awaiting_reply
      assert m3.peer_max_frame == 32_768
      assert {:ok, [ack], <<>>} = HTTP2.feed(<<>>, ack_wire)
      assert ack.type == :settings and HTTP2.ack?(ack)

      # SETTINGS ACK and PING ACK emit no actions.
      ack_frames =
        <<HTTP2.encode_frame!(HTTP2.settings_ack_frame())::binary,
          HTTP2.encode_frame!(HTTP2.ping_ack_frame(<<1::64>>))::binary>>

      assert {^m3, []} = RemoteXPC.step(m3, {:data, ack_frames})
    end

    test "rejects duplicate start outside :idle without emitting wire bytes" do
      {m1, _} = RemoteXPC.step(RemoteXPC.new(), {:start, nil})

      assert {^m1,
              [{:reply, {:error, %Error{reason: :invalid_state, detail: :awaiting_settings}}}]} =
               RemoteXPC.step(m1, {:start, nil})

      {m2, _preface, _init} = advance_to_awaiting_reply(nil)

      assert {^m2, [{:reply, {:error, %Error{reason: :invalid_state, detail: :awaiting_reply}}}]} =
               RemoteXPC.step(m2, {:start, nil})

      {closed, _} = RemoteXPC.step(m2, :closed)

      assert {^closed, [{:reply, {:error, %Error{reason: :closed}}}]} =
               RemoteXPC.step(closed, {:start, nil})
    end
  end

  describe "stream isolation regression (#244)" do
    test "stream 3 control data between two stream 1 fragments does not corrupt stream 1 XPC reassembly" do
      {m2, _preface, _init} = advance_to_awaiting_reply()
      peer_info = sample_peer_info()

      {:ok, info_xpc} = XPC.encode_message(peer_info, 1, [])

      # Split right in the middle of the XPC header/body so any interleaved bytes would corrupt it.
      <<frag1::binary-size(17), frag2::binary>> = info_xpc

      {:ok, s3_ctrl_nil} = XPC.encode_message(nil, 42, [])
      {:ok, s3_ctrl_empty} = XPC.encode_message(%{}, 43, [])
      # Also split a stream 3 control message so stream 3 retains its own partial bytes.
      <<s3_partial_a::binary-size(10), _s3_partial_b::binary>> = s3_ctrl_nil

      # Step 1: Fragment 1 arrives on stream 1.
      {m3, []} = RemoteXPC.step(m2, {:data, HTTP2.encode_frame!(HTTP2.data_frame(1, frag1))})
      assert m3.phase == :awaiting_reply
      assert m3.xpc_buffer_1 == frag1
      assert m3.xpc_buffer_3 == <<>>

      # Step 2: Stream 3 receives complete control messages AND a partial control fragment.
      s3_interleaved =
        <<HTTP2.encode_frame!(HTTP2.data_frame(3, s3_ctrl_nil))::binary,
          HTTP2.encode_frame!(HTTP2.data_frame(3, s3_ctrl_empty))::binary,
          HTTP2.encode_frame!(HTTP2.data_frame(3, s3_partial_a))::binary>>

      {m4, []} = RemoteXPC.step(m3, {:data, s3_interleaved})
      assert m4.phase == :awaiting_reply
      assert m4.xpc_buffer_1 == frag1
      assert m4.xpc_buffer_3 == s3_partial_a

      # Step 3: Fragment 2 arrives on stream 1 and cleanly completes the directory reply.
      {m5, actions} = RemoteXPC.step(m4, {:data, HTTP2.encode_frame!(HTTP2.data_frame(1, frag2))})
      assert m5.phase == :closed
      assert [{:reply, {:ok, ^peer_info}}, :close] = actions
    end

    test "stream 1 control data between two stream 3 fragments does not corrupt stream 3 XPC reassembly" do
      {m2, _preface, _init} = advance_to_awaiting_reply()
      peer_info = sample_peer_info()

      {:ok, info_xpc} = XPC.encode_message(peer_info, 1, [])
      <<frag1::binary-size(19), frag2::binary>> = info_xpc
      {:ok, s1_ctrl} = XPC.encode_message(%{}, 7, [])

      wire =
        <<HTTP2.encode_frame!(HTTP2.data_frame(3, frag1))::binary,
          HTTP2.encode_frame!(HTTP2.data_frame(1, s1_ctrl))::binary,
          HTTP2.encode_frame!(HTTP2.data_frame(3, frag2))::binary>>

      {m3, actions} = RemoteXPC.step(m2, {:data, wire})
      assert m3.phase == :closed
      assert [{:reply, {:ok, ^peer_info}}, :close] = actions
    end
  end

  describe "flow control replenishment" do
    test "replenishes HTTP/2 receive window when inbound DATA crosses threshold" do
      {m2, _preface, _init} = advance_to_awaiting_reply(nil)

      big_blob = :binary.copy("A", 300_000)

      {:ok, big_xpc} =
        XPC.encode_message(%{"Blob" => {:data, big_blob}, "Services" => %{}}, 1, [])

      frames =
        for <<chunk::binary-size(16_384) <- big_xpc>>, into: <<>> do
          HTTP2.encode_frame!(HTTP2.data_frame(1, chunk))
        end

      rem_len = rem(byte_size(big_xpc), 16_384)
      tail = binary_part(big_xpc, byte_size(big_xpc) - rem_len, rem_len)
      wire = <<frames::binary, HTTP2.encode_frame!(HTTP2.data_frame(1, tail))::binary>>

      {m3, actions} = RemoteXPC.step(m2, {:data, wire})
      assert m3.phase == :closed

      window_updates =
        actions
        |> Enum.flat_map(fn
          {:send, bin} ->
            {:ok, fs, _} = HTTP2.feed(<<>>, bin)
            Enum.filter(fs, &(&1.type == :window_update))

          _ ->
            []
        end)

      assert Enum.any?(window_updates, &(&1.stream_id == 0))
      assert Enum.any?(window_updates, &(&1.stream_id == 1))
      assert Enum.any?(actions, &match?({:reply, {:ok, %{"Services" => %{}}}}, &1))
      assert List.last(actions) == :close
    end

    test "handles padded DATA frames and ignores non-control stream DATA while tracking connection window" do
      {m2, _preface, _init} = advance_to_awaiting_reply(nil)
      peer_info = sample_peer_info()
      {:ok, info_xpc} = XPC.encode_message(peer_info, 1, [])

      # Construct a PADDED DATA frame (flag 0x08) with 4 bytes of padding.
      padded_frame = %{
        type: :data,
        flags: 0x08,
        stream_id: 1,
        payload: <<4, info_xpc::binary, 0, 0, 0, 0>>
      }

      ignored_stream_data = HTTP2.encode_frame!(HTTP2.data_frame(5, "ignored"))

      wire = <<ignored_stream_data::binary, HTTP2.encode_frame!(padded_frame)::binary>>
      {m3, actions} = RemoteXPC.step(m2, {:data, wire})
      assert m3.phase == :closed
      assert [{:reply, {:ok, ^peer_info}}, :close] = actions
    end
  end

  describe "terminal events and timeouts" do
    test "GOAWAY fails promptly and closes" do
      {m1, _} = RemoteXPC.step(RemoteXPC.new(), {:start, nil})
      goaway = HTTP2.encode_frame!(HTTP2.goaway_frame(1, 0x2, "internal"))

      {closed, actions} = RemoteXPC.step(m1, {:data, goaway})
      assert closed.phase == :closed

      assert [
               {:reply,
                {:error,
                 %Error{
                   reason: :xpc_error,
                   detail: {:goaway, %{last_stream_id: 1, error_code: 2, debug_data: "internal"}}
                 }}},
               :close
             ] = actions
    end

    test "RST_STREAM on stream 1 or 3 fails and closes; RST_STREAM on other stream is ignored" do
      {m2, _preface, _init} = advance_to_awaiting_reply(nil)

      # Stream 5 RST_STREAM is ignored
      rst5 = HTTP2.encode_frame!(HTTP2.rst_stream_frame(5, 0x8))
      assert {^m2, []} = RemoteXPC.step(m2, {:data, rst5})

      # Stream 1 and Stream 3 RST_STREAM fail and close
      for sid <- [1, 3] do
        rst = HTTP2.encode_frame!(HTTP2.rst_stream_frame(sid, 0x8))
        {closed, actions} = RemoteXPC.step(m2, {:data, rst})
        assert closed.phase == :closed

        assert [
                 {:reply, {:error, %Error{reason: :xpc_error, detail: {:rst_stream, ^sid, 0x8}}}},
                 :close
               ] = actions
      end
    end

    test "invalid HTTP/2 or XPC frames fail and close" do
      {m2, _preface, _init} = advance_to_awaiting_reply(nil)

      # Invalid HTTP/2 SETTINGS ACK with non-empty payload
      bad_h2 = <<1::unsigned-big-24, 4, 1, 0::1, 0::31, 0>>
      {c1, a1} = RemoteXPC.step(m2, {:data, bad_h2})
      assert c1.phase == :closed
      assert [{:reply, {:error, %Error{reason: :invalid_frame}}}, :close] = a1

      # Invalid XPC header magic on stream 1
      bad_xpc = HTTP2.encode_frame!(HTTP2.data_frame(1, <<0::unsigned-little-32, 0::160>>))
      {c2, a2} = RemoteXPC.step(m2, {:data, bad_xpc})
      assert c2.phase == :closed

      assert [
               {:reply, {:error, %Error{reason: :invalid_frame, detail: :invalid_xpc_header}}},
               :close
             ] = a2
    end

    test "rejects stream frames arriving before peer SETTINGS" do
      {m1, _preface} = RemoteXPC.step(RemoteXPC.new(), {:start, nil})

      for frame <- [
            HTTP2.data_frame(1, <<1, 2, 3, 4>>),
            HTTP2.headers_frame(1)
          ] do
        wire = HTTP2.encode_frame!(frame)
        {closed, actions} = RemoteXPC.step(m1, {:data, wire})
        assert closed.phase == :closed

        assert [
                 {:reply,
                  {:error,
                   %Error{reason: :invalid_frame, detail: :unexpected_frame_before_settings}}},
                 :close
               ] = actions
      end
    end

    test "DATA with END_STREAM succeeds when carrying a complete reply and fails promptly on truncated XPC" do
      {m2, _preface, _init} = advance_to_awaiting_reply(nil)

      reply = %{"Services" => %{"com.apple.svc" => %{"Port" => "49152"}}}
      {:ok, reply_xpc} = XPC.encode_message(reply, 1, [])
      complete_fin = HTTP2.encode_frame!(HTTP2.data_frame(1, reply_xpc, true))

      {done, ok_actions} = RemoteXPC.step(m2, {:data, complete_fin})
      assert done.phase == :closed
      assert [{:reply, {:ok, ^reply}}, :close] = ok_actions

      # Truncated XPC payload with END_STREAM on stream 1 or stream 3 fails promptly.
      truncated = binary_part(reply_xpc, 0, 12)

      for sid <- [1, 3] do
        fin_truncated = HTTP2.encode_frame!(HTTP2.data_frame(sid, truncated, true))
        {closed, err_actions} = RemoteXPC.step(m2, {:data, fin_truncated})
        assert closed.phase == :closed

        assert [
                 {:reply, {:error, %Error{reason: :invalid_frame, detail: :incomplete_xpc_body}}},
                 :close
               ] = err_actions
      end
    end

    test "timeout is ignored in :idle and :closed, and closes in :awaiting_settings and :awaiting_reply" do
      idle = RemoteXPC.new()
      assert {^idle, []} = RemoteXPC.step(idle, :timeout)

      {awaiting_settings, _} = RemoteXPC.step(idle, {:start, nil})
      {c1, a1} = RemoteXPC.step(awaiting_settings, :timeout)
      assert c1.phase == :closed
      assert [{:reply, {:error, %Error{reason: :timeout}}}, :close] = a1
      assert {^c1, []} = RemoteXPC.step(c1, :timeout)

      {awaiting_reply, _preface, _init} = advance_to_awaiting_reply(nil)
      {c2, a2} = RemoteXPC.step(awaiting_reply, :timeout)
      assert c2.phase == :closed
      assert [{:reply, {:error, %Error{reason: :timeout}}}, :close] = a2
    end

    test "closed and transport error fail and close; subsequent events in :closed are no-ops" do
      {m2, _preface, _init} = advance_to_awaiting_reply(nil)

      {c1, a1} = RemoteXPC.step(m2, :closed)
      assert c1.phase == :closed
      assert [{:reply, {:error, %Error{reason: :closed}}}, :close] = a1
      assert {^c1, []} = RemoteXPC.step(c1, :closed)
      assert {^c1, []} = RemoteXPC.step(c1, {:data, <<1, 2, 3>>})

      {c2, a2} = RemoteXPC.step(m2, {:error, :econnreset})
      assert c2.phase == :closed

      assert [{:reply, {:error, %Error{reason: :transport_error, detail: :econnreset}}}, :close] =
               a2
    end
  end
end
