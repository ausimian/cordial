defmodule Cordial.RSD.RemoteXPCTest do
  use ExUnit.Case, async: true

  alias Cordial.{Channel, Deadline, Error}
  alias Cordial.RSD.RemoteXPC
  alias Cordial.Wire.{HTTP2, XPC}

  defmodule ScriptedTransport do
    @behaviour Cordial.Transport

    @impl true
    def connect(_ep, _timeout), do: {:error, :unsupported}

    @impl true
    def send(agent, payload, timeout) do
      bin = IO.iodata_to_binary(payload)

      step =
        Agent.get_and_update(agent, fn state ->
          state = %{state | sends: state.sends ++ [{bin, timeout}]}

          case state.send_replies do
            [reply | rest] -> {reply, %{state | send_replies: rest}}
            [] -> {:ok, state}
          end
        end)

      resolve_step(step)
    end

    @impl true
    def recv(agent, length, timeout) do
      step =
        Agent.get_and_update(agent, fn state ->
          state = %{state | recvs: state.recvs ++ [{length, timeout}]}

          case state.recv_replies do
            [reply | rest] -> {reply, %{state | recv_replies: rest}}
            [] -> {{:error, :closed}, state}
          end
        end)

      resolve_step(step)
    end

    @impl true
    def setopts(_agent, _opts), do: :ok

    @impl true
    def controlling_process(_agent, _pid), do: :ok

    @impl true
    def upgrade_tls(_agent, _creds, _timeout), do: {:error, :unsupported}

    @impl true
    def close(agent), do: close(agent, :default)

    @impl true
    def close(agent, timeout) do
      Agent.update(agent, fn state -> %{state | closes: state.closes ++ [timeout]} end)
      :ok
    end

    @impl true
    def handle_msg(_msg, _agent), do: :ignore

    defp resolve_step(fun) when is_function(fun, 0), do: fun.()
    defp resolve_step(other), do: other
  end

  defp new_scripted_channel(opts) do
    agent =
      start_supervised!(
        {Agent,
         fn ->
           %{
             send_replies: Keyword.get(opts, :send_replies, []),
             recv_replies: Keyword.get(opts, :recv_replies, []),
             sends: [],
             recvs: [],
             closes: []
           }
         end},
        id: make_ref()
      )

    {Channel.new(ScriptedTransport, agent, false), agent}
  end

  defp peer_settings_wire do
    HTTP2.settings_frame(max_frame_size: 16_384, initial_window_size: 1_048_576)
    |> HTTP2.encode_frame!()
  end

  defp sample_peer_info do
    %{
      "MessageType" => "Handshake",
      "Properties" => %{"UniqueDeviceID" => "00008120-DRIVER"},
      "Services" => %{
        "com.apple.coredevice.appservice" => %{"Port" => "56004"}
      }
    }
  end

  describe "PING acknowledgement write failure regression (#244)" do
    test "fails promptly and exactly once if PING ACK write fails in the same input batch as directory reply" do
      peer_info = sample_peer_info()
      {:ok, info_xpc} = XPC.encode_message(peer_info, 1, [])
      ping = HTTP2.encode_frame!(HTTP2.ping_frame(<<7::64>>))
      reply_batch = <<ping::binary, HTTP2.encode_frame!(HTTP2.data_frame(1, info_xpc))::binary>>

      # Send 1: client preface (ok)
      # Send 2: SETTINGS ACK + XPC init (ok)
      # Send 3: PING ACK -> FAILS with :econnreset!
      {ch, agent} =
        new_scripted_channel(
          send_replies: [:ok, :ok, {:error, :econnreset}],
          recv_replies: [{:ok, peer_settings_wire()}, {:ok, reply_batch}]
        )

      assert {:error, %Error{reason: :transport_error, detail: :econnreset}} =
               RemoteXPC.discover(ch, nil, Deadline.new(5_000))

      state = Agent.get(agent, & &1)

      # Exactly 3 sends (preface, init, failed PING ACK) and 2 recvs (no extra read after failure).
      assert length(state.sends) == 3
      assert length(state.recvs) == 2
      assert state.closes != []
    end

    test "returns :timeout promptly if PING ACK write times out in the same batch as directory reply" do
      peer_info = sample_peer_info()
      {:ok, info_xpc} = XPC.encode_message(peer_info, 1, [])
      ping = HTTP2.encode_frame!(HTTP2.ping_frame(<<8::64>>))
      reply_batch = <<ping::binary, HTTP2.encode_frame!(HTTP2.data_frame(1, info_xpc))::binary>>

      {ch, agent} =
        new_scripted_channel(
          send_replies: [:ok, :ok, {:error, :timeout}],
          recv_replies: [{:ok, peer_settings_wire()}, {:ok, reply_batch}]
        )

      assert {:error, %Error{reason: :timeout}} =
               RemoteXPC.discover(ch, nil, Deadline.new(5_000))

      state = Agent.get(agent, & &1)
      assert length(state.sends) == 3
      assert length(state.recvs) == 2
      assert state.closes != []
    end

    test "succeeds when PING ACK write succeeds in the same batch as directory reply" do
      peer_info = sample_peer_info()
      {:ok, info_xpc} = XPC.encode_message(peer_info, 1, [])
      ping = HTTP2.encode_frame!(HTTP2.ping_frame(<<9::64>>))
      reply_batch = <<ping::binary, HTTP2.encode_frame!(HTTP2.data_frame(1, info_xpc))::binary>>

      {ch, agent} =
        new_scripted_channel(
          send_replies: [:ok, :ok, :ok],
          recv_replies: [{:ok, peer_settings_wire()}, {:ok, reply_batch}]
        )

      assert {:ok, ^peer_info} = RemoteXPC.discover(ch, nil, Deadline.new(5_000))

      state = Agent.get(agent, & &1)
      assert length(state.sends) == 3
      {ping_ack_wire, _timeout} = Enum.at(state.sends, 2)

      assert {:ok, [%{type: :ping, payload: <<9::64>>} = ack], <<>>} =
               HTTP2.feed(<<>>, ping_ack_wire)

      assert HTTP2.ack?(ack)
      assert state.closes != []
    end
  end

  describe "single absolute deadline, timeouts before/after SETTINGS, and late replies" do
    test "fails immediately without I/O when deadline is already expired" do
      {ch, agent} = new_scripted_channel([])

      assert {:error, %Error{reason: :timeout}} = RemoteXPC.discover(ch, nil, Deadline.new(0))

      state = Agent.get(agent, & &1)
      assert state.sends == []
      assert state.recvs == []
      assert state.closes == [0]
    end

    test "times out before peer SETTINGS and closes channel" do
      {ch, agent} =
        new_scripted_channel(
          send_replies: [:ok],
          recv_replies: [{:error, :timeout}]
        )

      assert {:error, %Error{reason: :timeout}} = RemoteXPC.discover(ch, nil, Deadline.new(5_000))

      state = Agent.get(agent, & &1)
      assert length(state.sends) == 1
      assert length(state.recvs) == 1
      assert state.closes != []
    end

    test "times out after peer SETTINGS while awaiting directory reply and closes channel" do
      {ch, agent} =
        new_scripted_channel(
          send_replies: [:ok, :ok],
          recv_replies: [{:ok, peer_settings_wire()}, {:error, :timeout}]
        )

      assert {:error, %Error{reason: :timeout}} = RemoteXPC.discover(ch, nil, Deadline.new(5_000))

      state = Agent.get(agent, & &1)
      assert length(state.sends) == 2
      assert length(state.recvs) == 2
      assert state.closes != []
    end

    test "treats a late directory reply arriving at/after deadline expiry as :timeout and passes 0 close budget" do
      on_exit(fn -> Deadline.clear_now() end)
      Deadline.put_now(1_000)
      deadline = Deadline.new(500)

      peer_info = sample_peer_info()
      {:ok, info_xpc} = XPC.encode_message(peer_info, 1, [])
      reply_frame = HTTP2.encode_frame!(HTTP2.data_frame(1, info_xpc))

      {ch, agent} =
        new_scripted_channel(
          send_replies: [
            fn ->
              Deadline.put_now(1_100)
              :ok
            end,
            fn ->
              Deadline.put_now(1_250)
              :ok
            end
          ],
          recv_replies: [
            fn ->
              Deadline.put_now(1_200)
              {:ok, peer_settings_wire()}
            end,
            fn ->
              # Reply arrives after the 1_500ms absolute deadline expired!
              Deadline.put_now(1_500)
              {:ok, reply_frame}
            end
          ]
        )

      assert {:error, %Error{reason: :timeout}} = RemoteXPC.discover(ch, nil, deadline)

      state = Agent.get(agent, & &1)
      # Verify the single absolute deadline shrank monotonically across every step:
      # send1 @ 1000 -> 500, recv1 @ 1100 -> 400, send2 @ 1200 -> 300, recv2 @ 1250 -> 250, close @ 1500 -> 0.
      assert Enum.map(state.sends, &elem(&1, 1)) == [500, 300]
      assert Enum.map(state.recvs, &elem(&1, 1)) == [400, 250]
      assert Enum.all?(state.closes, &(&1 == 0))
    end

    test "reassembles fragmented stream 1 reply across stream 3 control data in synchronous driver" do
      peer_info = sample_peer_info()
      {:ok, info_xpc} = XPC.encode_message(peer_info, 1, [])
      <<frag1::binary-size(15), frag2::binary>> = info_xpc
      {:ok, s3_ctrl} = XPC.encode_message(%{}, 99, [])

      {ch, _agent} =
        new_scripted_channel(
          send_replies: [:ok, :ok],
          recv_replies: [
            {:ok, peer_settings_wire()},
            {:ok, HTTP2.encode_frame!(HTTP2.data_frame(1, frag1))},
            {:ok, HTTP2.encode_frame!(HTTP2.data_frame(3, s3_ctrl))},
            {:ok, HTTP2.encode_frame!(HTTP2.data_frame(1, frag2))}
          ]
        )

      assert {:ok, ^peer_info} = RemoteXPC.discover(ch, nil, Deadline.new(5_000))
    end
  end
end
