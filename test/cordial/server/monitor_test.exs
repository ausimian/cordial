defmodule Cordial.Server.MonitorTest do
  use ExUnit.Case, async: true

  alias Cordial.Codec.Mux
  alias Cordial.{Device, Error}
  alias Cordial.Server.Monitor
  alias Cordial.Test.{FakeTransport, TupleCodec}
  alias Cordial.Wire.MuxFrame

  defmodule BinaryOnlyCodec do
    @behaviour Cordial.Codec

    @impl true
    def encode(message), do: Mux.encode(message)

    @impl true
    def decode(frame) when is_binary(frame), do: Mux.decode(frame)
    def decode(_non_binary), do: {:error, Error.new(:invalid_frame, :binary_only)}
  end

  defp mux_frame!(tag, payload) do
    {:ok, frame} = Mux.encode(%{tag: tag, payload: payload})
    frame
  end

  defp attached_payload(id, udid) do
    %{
      "MessageType" => "Attached",
      "DeviceID" => id,
      "Properties" => %{
        "SerialNumber" => udid,
        "ConnectionType" => "USB",
        "ProductID" => 4776,
        "LocationID" => 100 + id
      }
    }
  end

  defp detached_payload(id) do
    %{"MessageType" => "Detached", "DeviceID" => id}
  end

  defp result_payload(number) do
    %{"MessageType" => "Result", "Number" => number}
  end

  describe "usbmuxd Listen stream via Codec.Mux and Wire.Buffer" do
    test "sends Listen, handles coalesced and fragmented binary frames, and broadcasts full Device structs" do
      {:ok, endpoint} = FakeTransport.start_link()

      {:ok, monitor} =
        Monitor.start_link(
          transport: FakeTransport,
          codec: Mux,
          endpoint: endpoint
        )

      # Verify outbound Listen request
      assert {:ok, listen_bin} = FakeTransport.peer_recv(endpoint, 200)
      assert {:ok, %{tag: 1, payload: listen_payload}} = Mux.decode(listen_bin)
      assert listen_payload["MessageType"] == "Listen"

      # Subscribe before Result 0 arrives: gets atomic empty snapshot
      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(monitor, tag)

      # Coalesce Result 0 + Attached(1) into a single TCP chunk
      coalesced =
        mux_frame!(1, result_payload(0)) <>
          mux_frame!(0, attached_payload(1, "UDID-1"))

      assert :ok = FakeTransport.peer_send(endpoint, coalesced)

      assert_receive {^tag, {:attached, %Device{id: 1, udid: "UDID-1", connection_type: :usb}}}
      assert {:ok, [%Device{id: 1, udid: "UDID-1"}]} = Monitor.devices(monitor)

      # Fragment Attached(2) across three partial TCP chunks
      attach2 = mux_frame!(0, attached_payload(2, "UDID-2"))
      <<part1::binary-size(7), part2::binary-size(15), part3::binary>> = attach2

      assert :ok = FakeTransport.peer_send(endpoint, part1)
      refute_receive {^tag, _}, 20
      assert :ok = FakeTransport.peer_send(endpoint, part2)
      refute_receive {^tag, _}, 20
      assert :ok = FakeTransport.peer_send(endpoint, part3)

      assert_receive {^tag, {:attached, %Device{id: 2, udid: "UDID-2"}}}

      # Unknown detach does not broadcast nil; known detach broadcasts full %Device{}
      assert :ok = FakeTransport.peer_send(endpoint, mux_frame!(0, detached_payload(999)))
      assert :ok = FakeTransport.peer_send(endpoint, mux_frame!(0, detached_payload(1)))

      assert_receive {^tag, {:detached, %Device{id: 1, udid: "UDID-1", connection_type: :usb}}}
      refute_receive {^tag, {:detached, nil}}, 20
      assert {:ok, [%Device{id: 2, udid: "UDID-2"}]} = Monitor.devices(monitor)

      :ok = GenServer.stop(monitor)
    end

    test "passes framed binaries to binary-only codecs and delivers valid frames before closing on a later bad frame" do
      {:ok, endpoint} = FakeTransport.start_link()

      {:ok, monitor} =
        Monitor.start_link(
          transport: FakeTransport,
          codec: BinaryOnlyCodec,
          endpoint: endpoint
        )

      assert {:ok, _listen_bin} = FakeTransport.peer_recv(endpoint, 200)
      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(monitor, tag)

      {:ok, bad_plist} = MuxFrame.encode_raw(1, 8, 0, "not a plist")

      coalesced =
        mux_frame!(1, result_payload(0)) <>
          mux_frame!(0, attached_payload(1, "UDID-1")) <>
          bad_plist

      assert :ok = FakeTransport.peer_send(endpoint, coalesced)

      assert_receive {^tag, {:attached, %Device{id: 1, udid: "UDID-1"}}}

      assert {:error, %Error{reason: :invalid_frame, detail: {:plist_decode, _}}} =
               Monitor.devices(monitor)
    end
  end

  describe "subscription scoping, idempotency, unsubscribe, and :DOWN cleanup" do
    test "scopes by {pid, tag}, deduplicates duplicate subscriptions, and cleans up on unsubscribe" do
      {:ok, endpoint} = FakeTransport.start_link()

      {:ok, monitor} =
        Monitor.start_link(
          transport: FakeTransport,
          codec: TupleCodec,
          endpoint: endpoint
        )

      assert {:ok, {:tuple_frame, %{tag: 1, payload: %{"MessageType" => "Listen"}}}} =
               FakeTransport.peer_recv(endpoint, 200)

      assert :ok =
               FakeTransport.peer_send(
                 endpoint,
                 {:tuple_frame, %{tag: 1, payload: result_payload(0)}}
               )

      assert {:ok, []} = Monitor.subscribe(monitor, :tag_a)
      # Duplicate {self(), :tag_a} is idempotent and does not add a second monitor
      assert {:ok, []} = Monitor.subscribe(monitor, :tag_a)
      assert {:ok, []} = Monitor.subscribe(monitor, :tag_b)

      state = :sys.get_state(monitor)
      assert length(state.subscribers) == 2

      assert :ok =
               FakeTransport.peer_send(
                 endpoint,
                 {:tuple_frame, %{tag: 0, payload: attached_payload(1, "UDID-1")}}
               )

      assert_receive {:tag_a, {:attached, %Device{id: 1, udid: "UDID-1"}}}
      assert_receive {:tag_b, {:attached, %Device{id: 1, udid: "UDID-1"}}}
      refute_receive {:tag_a, _}, 20

      # Unsubscribe :tag_a only; :tag_b remains active
      assert :ok = Monitor.unsubscribe(monitor, :tag_a)
      # Idempotent unsubscribe for unknown tag
      assert :ok = Monitor.unsubscribe(monitor, :tag_a)
      assert :ok = Monitor.unsubscribe(monitor, :never_subscribed)

      assert :ok =
               FakeTransport.peer_send(
                 endpoint,
                 {:tuple_frame, %{tag: 0, payload: detached_payload(1)}}
               )

      assert_receive {:tag_b, {:detached, %Device{id: 1, udid: "UDID-1"}}}
      refute_receive {:tag_a, _}, 20

      assert :ok = Monitor.unsubscribe(monitor, :tag_b)
      assert :sys.get_state(monitor).subscribers == []
      assert {:monitors, []} = Process.info(monitor, :monitors)
    end

    test "removes all subscriptions and monitors when a subscriber exits, and ignores foreign :DOWN" do
      {:ok, endpoint} = FakeTransport.start_link()

      {:ok, monitor} =
        Monitor.start_link(
          transport: FakeTransport,
          codec: TupleCodec,
          endpoint: endpoint
        )

      assert {:ok, _} = FakeTransport.peer_recv(endpoint, 200)

      assert :ok =
               FakeTransport.peer_send(
                 endpoint,
                 {:tuple_frame, %{tag: 1, payload: result_payload(0)}}
               )

      assert {:ok, []} = Monitor.subscribe(monitor, :keep_alive)

      parent = self()

      sub_pid =
        spawn(fn ->
          {:ok, []} = Monitor.subscribe(monitor, :sub_one)
          {:ok, []} = Monitor.subscribe(monitor, :sub_two)
          send(parent, :subscribed)

          receive do
            :crash -> exit(:boom)
          end
        end)

      assert_receive :subscribed
      assert length(:sys.get_state(monitor).subscribers) == 3

      # Foreign :DOWN must not remove live subscribers
      send(monitor, {:DOWN, make_ref(), :process, sub_pid, :fake})
      assert {:ok, []} = Monitor.devices(monitor)
      assert length(:sys.get_state(monitor).subscribers) == 3

      # Crash subscriber and wait for monitor to process its own :DOWN cleanup
      ref = Process.monitor(sub_pid)
      send(sub_pid, :crash)
      assert_receive {:DOWN, ^ref, :process, ^sub_pid, :boom}

      wait_until(fn -> length(:sys.get_state(monitor).subscribers) == 1 end)

      assert [{^parent, :keep_alive, mon_ref}] = :sys.get_state(monitor).subscribers
      assert is_reference(mon_ref)
      assert {:monitors, [{:process, ^parent}]} = Process.info(monitor, :monitors)

      assert :ok = Monitor.unsubscribe(monitor, :keep_alive)
      assert {:monitors, []} = Process.info(monitor, :monitors)
    end
  end

  describe "lazy connect/2 and error handling" do
    test "supports starting :idle without endpoint and connecting via connect/2" do
      {:ok, endpoint} = FakeTransport.start_link()

      {:ok, monitor} =
        Monitor.start_link(
          transport: FakeTransport,
          codec: TupleCodec
        )

      assert {:error, %Error{reason: :invalid_state, detail: :idle}} = Monitor.devices(monitor)

      assert {:error, %Error{reason: :invalid_state, detail: :idle}} =
               Monitor.subscribe(monitor, :t)

      assert :ok = Monitor.connect(monitor, endpoint)

      assert {:error, %Error{reason: :invalid_state, detail: :starting}} =
               Monitor.connect(monitor, endpoint)

      assert {:ok, _} = FakeTransport.peer_recv(endpoint, 200)

      assert :ok =
               FakeTransport.peer_send(
                 endpoint,
                 {:tuple_frame, %{tag: 1, payload: result_payload(0)}}
               )

      assert {:ok, []} = Monitor.devices(monitor)
    end

    test "transitions to :closed on Listen error, peer close, transport error, and malformed frames" do
      # 1. Non-zero Listen Result
      {:ok, ep1} = FakeTransport.start_link()
      {:ok, m1} = Monitor.start_link(transport: FakeTransport, codec: TupleCodec, endpoint: ep1)
      assert {:ok, _} = FakeTransport.peer_recv(ep1, 200)

      assert :ok =
               FakeTransport.peer_send(ep1, {:tuple_frame, %{tag: 1, payload: result_payload(1)}})

      wait_until(fn -> :sys.get_state(m1).phase == :closed end)
      assert {:error, %Error{reason: :usbmux_error, detail: :bad_command}} = Monitor.devices(m1)

      assert {:error, %Error{reason: :usbmux_error, detail: :bad_command}} =
               Monitor.subscribe(m1, :t)

      # 2. Peer close mid-frame clears buffered bytes and still allows unsubscribe cleanup
      {:ok, ep2} = FakeTransport.start_link()
      {:ok, m2} = Monitor.start_link(transport: FakeTransport, codec: Mux, endpoint: ep2)
      assert {:ok, _} = FakeTransport.peer_recv(ep2, 200)
      assert {:ok, []} = Monitor.subscribe(m2, :t)
      partial = binary_part(mux_frame!(1, result_payload(0)), 0, 12)
      assert :ok = FakeTransport.peer_send(ep2, partial)
      assert :ok = FakeTransport.peer_close(ep2)

      wait_until(fn -> :sys.get_state(m2).phase == :closed end)
      assert {:error, %Error{reason: :closed}} = Monitor.devices(m2)
      assert :sys.get_state(m2).buffer.data == <<>>
      assert :ok = Monitor.unsubscribe(m2, :t)
      assert :sys.get_state(m2).subscribers == []

      # 3. Transport error
      {:ok, ep3} = FakeTransport.start_link()
      {:ok, m3} = Monitor.start_link(transport: FakeTransport, codec: TupleCodec, endpoint: ep3)
      assert {:ok, _} = FakeTransport.peer_recv(ep3, 200)
      assert :ok = FakeTransport.peer_error(ep3, :econnreset)

      wait_until(fn -> :sys.get_state(m3).phase == :closed end)
      assert {:error, %Error{reason: :transport_error, detail: :econnreset}} = Monitor.devices(m3)

      # 4. Malformed binary frame
      {:ok, ep4} = FakeTransport.start_link()
      {:ok, m4} = Monitor.start_link(transport: FakeTransport, codec: Mux, endpoint: ep4)
      assert {:ok, _} = FakeTransport.peer_recv(ep4, 200)
      # Frame size < 16 bytes header is invalid
      assert :ok =
               FakeTransport.peer_send(
                 ep4,
                 <<4::unsigned-little-32, 1::little-32, 8::little-32, 1::little-32>>
               )

      wait_until(fn -> :sys.get_state(m4).phase == :closed end)

      assert {:error, %Error{reason: :invalid_frame, detail: :size_too_small}} =
               Monitor.devices(m4)
    end

    test "returns {:error, %Error{}} from start_link when initial connect fails and closes socket on terminate" do
      Process.flag(:trap_exit, true)
      {:ok, failed_ep} = FakeTransport.start_link(connect_result: {:error, :econnrefused})

      assert {:error, %Error{reason: :transport_error, detail: :econnrefused}} =
               Monitor.start_link(transport: FakeTransport, codec: Mux, endpoint: failed_ep)

      {:ok, ep} = FakeTransport.start_link(notify: self())
      {:ok, m} = Monitor.start_link(transport: FakeTransport, codec: Mux, endpoint: ep)
      assert_receive {:fake_transport_connected, id}
      assert_receive {:fake_transport_sent, ^id, _listen}

      :ok = GenServer.stop(m)
      assert_receive {:fake_transport_closed, ^id}
    end
  end

  defp wait_until(pred, attempts \\ 100)

  defp wait_until(pred, 0) do
    assert pred.()
  end

  defp wait_until(pred, attempts) do
    if pred.() do
      :ok
    else
      Process.sleep(1)
      wait_until(pred, attempts - 1)
    end
  end
end
