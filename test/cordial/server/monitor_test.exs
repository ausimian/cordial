defmodule Cordial.Server.MonitorTest do
  use ExUnit.Case, async: true

  alias Cordial.Codec.Mux
  alias Cordial.{Device, Error}
  alias Cordial.Server.Monitor
  alias Cordial.Test.{FakeTransport, Sync, TupleCodec}
  alias Cordial.Wire.MuxFrame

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
      assert {:ok, listen_bin} = FakeTransport.peer_recv(endpoint, 5_000)
      assert {:ok, %{tag: 1, payload: listen_payload}} = MuxFrame.decode_plist(listen_bin)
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

      assert {:ok,
              [
                %Device{
                  id: 1,
                  udid: "UDID-1",
                  origin: %{endpoint: ^endpoint, transport: FakeTransport}
                }
              ]} = Monitor.devices(monitor)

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

    test "delivers valid frames before closing on a later bad frame" do
      {:ok, endpoint} = FakeTransport.start_link()

      {:ok, monitor} =
        Monitor.start_link(
          transport: FakeTransport,
          codec: Mux,
          endpoint: endpoint
        )

      assert {:ok, _listen_bin} = FakeTransport.peer_recv(endpoint, 5_000)
      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(monitor, tag)

      {:ok, bad_plist} = MuxFrame.encode_raw(1, 8, 0, "not a plist")

      coalesced =
        mux_frame!(1, result_payload(0)) <>
          mux_frame!(0, attached_payload(1, "UDID-1")) <>
          bad_plist

      assert :ok = FakeTransport.peer_send(endpoint, coalesced)

      assert_receive {^tag, {:attached, %Device{id: 1, udid: "UDID-1"}}}

      assert_receive {^tag, {:error, %Error{reason: :invalid_frame, detail: {:plist_decode, _}}}}

      assert {:error, %Error{reason: :invalid_frame, detail: {:plist_decode, _}}} =
               Monitor.devices(monitor)

      assert :sys.get_state(monitor).subscribers == []
      assert {:monitors, []} = Process.info(monitor, :monitors)
    end

    test "delivers valid prefix frames before closing on a trailing bad mux header in the same TCP chunk" do
      # 1. Valid Result + Attached followed by a size_too_small header in one chunk
      {:ok, ep1} = FakeTransport.start_link()

      {:ok, m1} =
        Monitor.start_link(
          transport: FakeTransport,
          codec: Mux,
          endpoint: ep1
        )

      assert {:ok, _listen_bin} = FakeTransport.peer_recv(ep1, 5_000)
      tag1 = make_ref()
      assert {:ok, []} = Monitor.subscribe(m1, tag1)

      bad_small_header =
        <<4::unsigned-little-32, 1::unsigned-little-32, 8::unsigned-little-32,
          0::unsigned-little-32>>

      coalesced1 =
        mux_frame!(1, result_payload(0)) <>
          mux_frame!(0, attached_payload(1, "UDID-1")) <>
          bad_small_header

      assert :ok = FakeTransport.peer_send(ep1, coalesced1)

      assert_receive {^tag1, {:attached, %Device{id: 1, udid: "UDID-1"}}}

      assert_receive {^tag1, {:error, %Error{reason: :invalid_frame, detail: :size_too_small}}}

      assert {:error, %Error{reason: :invalid_frame, detail: :size_too_small}} =
               Monitor.devices(m1)

      assert :sys.get_state(m1).subscribers == []
      assert {:monitors, []} = Process.info(m1, :monitors)

      # 2. Earlier bad plist in the prefix surfaces before a later bad header
      {:ok, ep2} = FakeTransport.start_link()

      {:ok, m2} =
        Monitor.start_link(
          transport: FakeTransport,
          codec: Mux,
          endpoint: ep2
        )

      assert {:ok, _listen_bin} = FakeTransport.peer_recv(ep2, 5_000)
      tag2 = make_ref()
      assert {:ok, []} = Monitor.subscribe(m2, tag2)

      {:ok, bad_plist} = MuxFrame.encode_raw(1, 8, 0, "not a plist")

      coalesced2 =
        mux_frame!(1, result_payload(0)) <>
          mux_frame!(0, attached_payload(2, "UDID-2")) <>
          bad_plist <>
          bad_small_header

      assert :ok = FakeTransport.peer_send(ep2, coalesced2)

      assert_receive {^tag2, {:attached, %Device{id: 2, udid: "UDID-2"}}}

      assert_receive {^tag2, {:error, %Error{reason: :invalid_frame, detail: {:plist_decode, _}}}}

      assert {:error, %Error{reason: :invalid_frame, detail: {:plist_decode, _}}} =
               Monitor.devices(m2)
    end

    test "honors :max_frame_size above 16 MiB in the default Codec.Mux and validates upper bound" do
      Process.flag(:trap_exit, true)

      assert {:error, %Error{reason: :invalid_option, detail: {:max_frame_size, 0x1_0000_0000}}} =
               Monitor.start_link(transport: FakeTransport, max_frame_size: 0x1_0000_0000)

      max_limit = 17 * 1024 * 1024
      {:ok, endpoint} = FakeTransport.start_link()

      {:ok, monitor} =
        Monitor.start_link(
          transport: FakeTransport,
          endpoint: endpoint,
          max_frame_size: max_limit
        )

      assert {:ok, _listen_bin} = FakeTransport.peer_recv(endpoint, 5_000)
      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(monitor, tag)

      large_attach =
        Map.put(
          attached_payload(7, "UDID-LARGE"),
          "Padding",
          %Pealist.Data{bytes: :binary.copy(<<0>>, 16 * 1024 * 1024 + 1024)}
        )

      {:ok, bplist} = Pealist.encode_binary(large_attach)
      {:ok, large_frame} = MuxFrame.encode_raw(1, 8, 0, bplist, max_limit)
      assert byte_size(large_frame) > 16 * 1024 * 1024

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               MuxFrame.decode_plist(large_frame)

      assert :ok = FakeTransport.peer_send(endpoint, mux_frame!(1, result_payload(0)))
      assert :ok = FakeTransport.peer_send(endpoint, large_frame)

      assert_receive {^tag, {:attached, %Device{id: 7, udid: "UDID-LARGE"}}}, 5_000
      assert {:ok, [%Device{id: 7, udid: "UDID-LARGE"}]} = Monitor.devices(monitor)

      :ok = GenServer.stop(monitor)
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
               FakeTransport.peer_recv(endpoint, 5_000)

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

      assert {:ok, _} = FakeTransport.peer_recv(endpoint, 5_000)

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

      assert {:ok, _} = FakeTransport.peer_recv(endpoint, 5_000)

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
      assert {:ok, _} = FakeTransport.peer_recv(ep1, 5_000)

      assert :ok =
               FakeTransport.peer_send(ep1, {:tuple_frame, %{tag: 1, payload: result_payload(1)}})

      wait_until(fn -> :sys.get_state(m1).phase == :closed end)
      assert {:error, %Error{reason: :usbmux_error, detail: :bad_command}} = Monitor.devices(m1)

      assert {:error, %Error{reason: :usbmux_error, detail: :bad_command}} =
               Monitor.subscribe(m1, :t)

      # 2. Peer close mid-frame still notifies subscribers and allows unsubscribe cleanup
      {:ok, ep2} = FakeTransport.start_link()
      {:ok, m2} = Monitor.start_link(transport: FakeTransport, codec: Mux, endpoint: ep2)
      assert {:ok, _} = FakeTransport.peer_recv(ep2, 5_000)
      assert {:ok, []} = Monitor.subscribe(m2, :t)
      partial = binary_part(mux_frame!(1, result_payload(0)), 0, 12)
      assert :ok = FakeTransport.peer_send(ep2, partial)
      assert :ok = FakeTransport.peer_close(ep2)

      wait_until(fn -> :sys.get_state(m2).phase == :closed end)
      assert_receive {:t, :closed}
      assert {:error, %Error{reason: :closed}} = Monitor.devices(m2)
      assert :sys.get_state(m2).subscribers == []
      assert {:monitors, []} = Process.info(m2, :monitors)
      assert :ok = Monitor.unsubscribe(m2, :t)
      assert :sys.get_state(m2).subscribers == []

      # 3. Transport error
      {:ok, ep3} = FakeTransport.start_link()
      {:ok, m3} = Monitor.start_link(transport: FakeTransport, codec: TupleCodec, endpoint: ep3)
      assert {:ok, _} = FakeTransport.peer_recv(ep3, 5_000)
      assert :ok = FakeTransport.peer_error(ep3, :econnreset)

      wait_until(fn -> :sys.get_state(m3).phase == :closed end)
      assert {:error, %Error{reason: :transport_error, detail: :econnreset}} = Monitor.devices(m3)

      # 4. Malformed binary frame
      {:ok, ep4} = FakeTransport.start_link()
      {:ok, m4} = Monitor.start_link(transport: FakeTransport, codec: Mux, endpoint: ep4)
      assert {:ok, _} = FakeTransport.peer_recv(ep4, 5_000)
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

      {:ok, timeout_ep} = FakeTransport.start_link(connect_result: {:error, :timeout})

      assert {:error, %Error{reason: :timeout}} =
               Monitor.start_link(transport: FakeTransport, codec: Mux, endpoint: timeout_ep)

      {:ok, ep} = FakeTransport.start_link(notify: self())
      {:ok, m} = Monitor.start_link(transport: FakeTransport, codec: Mux, endpoint: ep)
      assert_receive {:fake_transport_connected, id}
      assert_receive {:fake_transport_sent, ^id, _listen}

      :ok = GenServer.stop(m)
      assert_receive {:fake_transport_closed, ^id}
    end
  end

  describe "terminal stream closure notifications and :stop_on_close?" do
    test "notifies all current subscribers once on peer close and transport error and clears monitors" do
      {:ok, ep1} = FakeTransport.start_link()
      {:ok, m1} = Monitor.start_link(transport: FakeTransport, codec: TupleCodec, endpoint: ep1)
      assert {:ok, _} = FakeTransport.peer_recv(ep1, 5_000)

      assert :ok =
               FakeTransport.peer_send(ep1, {:tuple_frame, %{tag: 1, payload: result_payload(0)}})

      assert {:ok, []} = Monitor.subscribe(m1, :tag_a)
      assert {:ok, []} = Monitor.subscribe(m1, :tag_b)

      parent = self()

      other_sub =
        spawn_link(fn ->
          {:ok, []} = Monitor.subscribe(m1, :other_tag)
          send(parent, :other_subscribed)

          receive do
            {:other_tag, event} -> send(parent, {:other_got, event})
          end
        end)

      assert_receive :other_subscribed
      assert :ok = FakeTransport.peer_close(ep1)

      assert_receive {:tag_a, :closed}
      assert_receive {:tag_b, :closed}
      assert_receive {:other_got, :closed}

      wait_until(fn -> :sys.get_state(m1).phase == :closed end)
      assert :sys.get_state(m1).subscribers == []
      assert {:monitors, []} = Process.info(m1, :monitors)
      assert Process.alive?(m1)

      # Subsequent stop must not emit duplicate terminal notifications
      :ok = GenServer.stop(m1)
      refute_receive {:tag_a, _}, 50
      refute_receive {:tag_b, _}, 50
      _ = other_sub

      # Transport error delivers {:error, %Error{}} once and clears monitors
      {:ok, ep2} = FakeTransport.start_link()
      {:ok, m2} = Monitor.start_link(transport: FakeTransport, codec: TupleCodec, endpoint: ep2)
      assert {:ok, _} = FakeTransport.peer_recv(ep2, 5_000)
      assert {:ok, []} = Monitor.subscribe(m2, :err_tag)

      assert :ok = FakeTransport.peer_error(ep2, :econnreset)
      assert_receive {:err_tag, {:error, %Error{reason: :transport_error, detail: :econnreset}}}
      wait_until(fn -> :sys.get_state(m2).phase == :closed end)
      assert :sys.get_state(m2).subscribers == []
      assert {:monitors, []} = Process.info(m2, :monitors)

      :ok = GenServer.stop(m2)
      refute_receive {:err_tag, _}, 50
    end

    test "notifies active subscribers with :closed when stopped cleanly via GenServer.stop/1" do
      {:ok, ep} = FakeTransport.start_link()
      {:ok, m} = Monitor.start_link(transport: FakeTransport, codec: TupleCodec, endpoint: ep)
      assert {:ok, _} = FakeTransport.peer_recv(ep, 5_000)

      assert :ok =
               FakeTransport.peer_send(ep, {:tuple_frame, %{tag: 1, payload: result_payload(0)}})

      assert {:ok, []} = Monitor.subscribe(m, :stop_tag)
      assert :ok = GenServer.stop(m)
      assert_receive {:stop_tag, :closed}
      refute_receive {:stop_tag, _}, 50
    end

    test "stops with {:shutdown, %Error{}} when stop_on_close?: true on peer close, error, and connect failure" do
      Process.flag(:trap_exit, true)

      # Invalid :stop_on_close? option is rejected
      assert {:error, %Error{reason: :invalid_option, detail: {:stop_on_close?, :yes}}} =
               Monitor.start_link(
                 transport: FakeTransport,
                 codec: TupleCodec,
                 stop_on_close?: :yes
               )

      # 1. Peer close notifies subscriber and exits with {:shutdown, %Error{reason: :closed}}
      {:ok, ep1} = FakeTransport.start_link()

      {:ok, m1} =
        Monitor.start_link(
          transport: FakeTransport,
          codec: TupleCodec,
          endpoint: ep1,
          stop_on_close?: true
        )

      assert {:ok, _} = FakeTransport.peer_recv(ep1, 5_000)

      assert :ok =
               FakeTransport.peer_send(ep1, {:tuple_frame, %{tag: 1, payload: result_payload(0)}})

      assert {:ok, []} = Monitor.subscribe(m1, :close_tag)
      ref1 = Process.monitor(m1)

      assert :ok = FakeTransport.peer_close(ep1)
      assert_receive {:close_tag, :closed}
      assert_receive {:DOWN, ^ref1, :process, ^m1, {:shutdown, %Error{reason: :closed}}}
      assert_receive {:EXIT, ^m1, {:shutdown, %Error{reason: :closed}}}
      refute_receive {:close_tag, _}, 50

      # 2. Transport error notifies subscriber and exits with {:shutdown, %Error{reason: :transport_error}}
      {:ok, ep2} = FakeTransport.start_link()

      {:ok, m2} =
        Monitor.start_link(
          transport: FakeTransport,
          codec: TupleCodec,
          endpoint: ep2,
          stop_on_close?: true
        )

      assert {:ok, _} = FakeTransport.peer_recv(ep2, 5_000)
      assert {:ok, []} = Monitor.subscribe(m2, :err_tag)
      ref2 = Process.monitor(m2)

      assert :ok = FakeTransport.peer_error(ep2, :econnreset)
      assert_receive {:err_tag, {:error, %Error{reason: :transport_error, detail: :econnreset}}}

      assert_receive {:DOWN, ^ref2, :process, ^m2,
                      {:shutdown, %Error{reason: :transport_error, detail: :econnreset}}}

      assert_receive {:EXIT, ^m2,
                      {:shutdown, %Error{reason: :transport_error, detail: :econnreset}}}

      refute_receive {:err_tag, _}, 50

      # 3. Lazy connect/2 failure also stops when stop_on_close?: true
      {:ok, ep3} = FakeTransport.start_link(connect_result: {:error, :econnrefused})

      {:ok, m3} =
        Monitor.start_link(
          transport: FakeTransport,
          codec: TupleCodec,
          stop_on_close?: true
        )

      ref3 = Process.monitor(m3)

      assert {:error, %Error{reason: :transport_error, detail: :econnrefused}} =
               Monitor.connect(m3, ep3)

      assert_receive {:DOWN, ^ref3, :process, ^m3,
                      {:shutdown, %Error{reason: :transport_error, detail: :econnrefused}}}

      assert_receive {:EXIT, ^m3,
                      {:shutdown, %Error{reason: :transport_error, detail: :econnrefused}}}
    end
  end

  describe "exit trapping (:trap_exit?)" do
    test "rejects invalid :trap_exit? option" do
      Process.flag(:trap_exit, true)

      assert {:error, %Error{reason: :invalid_option, detail: {:trap_exit?, :yes}}} =
               Monitor.start_link(
                 transport: FakeTransport,
                 codec: TupleCodec,
                 trap_exit?: :yes
               )
    end

    test "direct start_link defaults trap_exit? to false so a short-lived starter exiting :normal leaves monitor alive" do
      {:ok, ep} = FakeTransport.start_link()

      task =
        Task.async(fn ->
          Monitor.start_link(transport: FakeTransport, codec: TupleCodec, endpoint: ep)
        end)

      assert {:ok, monitor} = Task.await(task, 5_000)
      on_exit(fn -> if Process.alive?(monitor), do: GenServer.stop(monitor) end)

      wait_until(fn ->
        assert Process.alive?(monitor)
        {:links, links} = Process.info(monitor, :links)
        not Process.alive?(task.pid) and task.pid not in links
      end)

      assert {:trap_exit, false} = Process.info(monitor, :trap_exit)
      assert {:ok, _} = FakeTransport.peer_recv(ep, 5_000)

      assert :ok =
               FakeTransport.peer_send(ep, {:tuple_frame, %{tag: 1, payload: result_payload(0)}})

      assert {:ok, []} = Monitor.devices(monitor)
      assert {:ok, []} = Monitor.subscribe(monitor, :handoff_tag)

      assert :ok =
               FakeTransport.peer_send(
                 ep,
                 {:tuple_frame, %{tag: 0, payload: attached_payload(1, "UDID-1")}}
               )

      assert_receive {:handoff_tag, {:attached, %Device{id: 1, udid: "UDID-1"}}}
    end

    test "direct start_link with stop_on_close?: true still leaves monitor alive when starter exits :normal" do
      {:ok, ep} = FakeTransport.start_link()

      task =
        Task.async(fn ->
          Monitor.start_link(
            transport: FakeTransport,
            codec: TupleCodec,
            endpoint: ep,
            stop_on_close?: true
          )
        end)

      assert {:ok, monitor} = Task.await(task, 5_000)
      on_exit(fn -> if Process.alive?(monitor), do: GenServer.stop(monitor) end)
      monitor_ref = Process.monitor(monitor)

      wait_until(fn ->
        assert Process.alive?(monitor)
        {:links, links} = Process.info(monitor, :links)
        not Process.alive?(task.pid) and task.pid not in links
      end)

      assert {:trap_exit, false} = Process.info(monitor, :trap_exit)
      assert {:ok, _} = FakeTransport.peer_recv(ep, 5_000)

      assert :ok =
               FakeTransport.peer_send(ep, {:tuple_frame, %{tag: 1, payload: result_payload(0)}})

      assert {:ok, []} = Monitor.subscribe(monitor, :close_tag)
      assert :ok = FakeTransport.peer_close(ep)
      assert_receive {:close_tag, :closed}

      assert_receive {:DOWN, ^monitor_ref, :process, ^monitor,
                      {:shutdown, %Error{reason: :closed}}}
    end

    test "direct start_link terminates without running terminate/2 on abnormal exit of a linked process" do
      {:ok, ep} = FakeTransport.start_link()

      task =
        Task.async(fn ->
          Monitor.start_link(transport: FakeTransport, codec: TupleCodec, endpoint: ep)
        end)

      assert {:ok, monitor} = Task.await(task, 5_000)
      on_exit(fn -> if Process.alive?(monitor), do: GenServer.stop(monitor) end)

      wait_until(fn ->
        assert Process.alive?(monitor)
        {:links, links} = Process.info(monitor, :links)
        not Process.alive?(task.pid) and task.pid not in links
      end)

      assert {:ok, _} = FakeTransport.peer_recv(ep, 5_000)

      assert :ok =
               FakeTransport.peer_send(ep, {:tuple_frame, %{tag: 1, payload: result_payload(0)}})

      assert {:ok, []} = Monitor.subscribe(monitor, :link_tag)
      monitor_ref = Process.monitor(monitor)

      # Link a non-parent third process and crash it: with trap_exit?: false the
      # monitor dies immediately without running terminate/2 or notifying subscribers.
      parent = self()

      linked_peer =
        spawn(fn ->
          Process.link(monitor)
          send(parent, :linked)

          receive do
            :crash -> exit(:boom)
          end
        end)

      assert_receive :linked, 5_000
      send(linked_peer, :crash)

      assert_receive {:DOWN, ^monitor_ref, :process, ^monitor, :boom}, 5_000
      refute_receive {:link_tag, :closed}, 50
    end

    test "trap_exit?: true ignores non-parent linked crashes and runs terminate/2 on parent :shutdown" do
      {:ok, ep} = FakeTransport.start_link(notify: self())
      parent = self()

      fake_sup =
        spawn(fn ->
          {:ok, monitor} =
            Monitor.start_link(
              transport: FakeTransport,
              codec: TupleCodec,
              endpoint: ep,
              trap_exit?: true
            )

          send(parent, {:started, monitor})

          receive do
            :shutdown_child ->
              Process.exit(monitor, :shutdown)
          end
        end)

      assert_receive {:started, monitor}, 5_000
      on_exit(fn -> if Process.alive?(monitor), do: GenServer.stop(monitor) end)
      assert_receive {:fake_transport_connected, id}, 5_000
      assert_receive {:fake_transport_sent, ^id, _listen}, 5_000
      assert {:trap_exit, true} = Process.info(monitor, :trap_exit)

      assert :ok =
               FakeTransport.peer_send(ep, {:tuple_frame, %{tag: 1, payload: result_payload(0)}})

      assert {:ok, []} = Monitor.subscribe(monitor, :shutdown_tag)

      # A non-parent linked process crashing delivers {:EXIT, peer, :boom} to
      # handle_info/2, which ignores it and keeps the monitor alive.
      linked_peer =
        spawn(fn ->
          Process.link(monitor)
          send(parent, :peer_linked)

          receive do
            :crash -> exit(:boom)
          end
        end)

      assert_receive :peer_linked, 5_000
      peer_ref = Process.monitor(linked_peer)
      send(linked_peer, :crash)
      assert_receive {:DOWN, ^peer_ref, :process, ^linked_peer, :boom}, 5_000

      wait_until(fn ->
        assert Process.alive?(monitor)
        {:links, links} = Process.info(monitor, :links)
        linked_peer not in links
      end)

      assert {:ok, []} = Monitor.devices(monitor)
      refute_receive {:shutdown_tag, :closed}, 50

      # Parent :shutdown runs terminate/2, notifies subscribers, and closes socket.
      monitor_ref = Process.monitor(monitor)
      send(fake_sup, :shutdown_child)

      assert_receive {:shutdown_tag, :closed}, 5_000
      assert_receive {:fake_transport_closed, ^id}, 5_000
      assert_receive {:DOWN, ^monitor_ref, :process, ^monitor, :shutdown}, 5_000
    end
  end

  defmodule HangingRecvTransport do
    @behaviour Cordial.Transport

    @impl true
    def connect(_endpoint, _timeout), do: {:ok, :hanging_sock}

    @impl true
    def send(:hanging_sock, _payload, _timeout), do: :ok

    @impl true
    def recv(:hanging_sock, _len, _timeout) do
      receive do
        :never -> :ok
      end
    end

    @impl true
    def setopts(:hanging_sock, _opts), do: :ok

    @impl true
    def controlling_process(:hanging_sock, _pid), do: :ok

    @impl true
    def upgrade_tls(_sock, _creds, _timeout), do: {:error, :unsupported}

    @impl true
    def close(_sock), do: :ok

    @impl true
    def handle_msg(_msg, _sock), do: :ignore
  end

  describe "synchronous Listen handshake (:await_listen? and :timeout)" do
    test "rejects invalid :await_listen? and :timeout options" do
      Process.flag(:trap_exit, true)

      assert {:error, %Error{reason: :invalid_option, detail: {:await_listen?, :yes}}} =
               Monitor.start_link(
                 transport: FakeTransport,
                 codec: TupleCodec,
                 await_listen?: :yes
               )

      assert {:error, %Error{reason: :invalid_option, detail: {:timeout, -1}}} =
               Monitor.start_link(
                 transport: FakeTransport,
                 codec: TupleCodec,
                 timeout: -1
               )

      assert {:error, %Error{reason: :invalid_option, detail: {:timeout, :soon}}} =
               Monitor.start_link(
                 transport: FakeTransport,
                 codec: TupleCodec,
                 timeout: :soon
               )
    end

    test "awaits fragmented Result 0, applies coalesced Attached frames, and preserves trailing partial frames" do
      {:ok, endpoint} = FakeTransport.start_link()

      ack = mux_frame!(1, result_payload(0))
      attach1 = mux_frame!(0, attached_payload(1, "UDID-COALESCED"))
      attach2 = mux_frame!(0, attached_payload(2, "UDID-SPLIT"))

      <<ack_p1::binary-size(10), ack_p2::binary>> = ack
      <<attach2_p1::binary-size(9), attach2_p2::binary>> = attach2

      peer =
        spawn_link(fn ->
          assert {:ok, listen_bin} = FakeTransport.peer_recv(endpoint, 5_000)

          assert {:ok, %{tag: 1, payload: %{"MessageType" => "Listen"}}} =
                   MuxFrame.decode_plist(listen_bin)

          assert :ok = FakeTransport.peer_send(endpoint, ack_p1)
          assert :ok = FakeTransport.peer_send(endpoint, ack_p2 <> attach1 <> attach2_p1)
        end)

      assert {:ok, monitor} =
               Monitor.start_link(
                 transport: FakeTransport,
                 codec: Mux,
                 endpoint: endpoint,
                 await_listen?: true,
                 timeout: 2_000
               )

      on_exit(fn -> if Process.alive?(monitor), do: GenServer.stop(monitor) end)

      # Monitor is already :listening and has applied coalesced Attached(1)
      assert :sys.get_state(monitor).phase == :listening
      assert {:ok, [%Device{id: 1, udid: "UDID-COALESCED"}]} = Monitor.devices(monitor)

      tag = make_ref()
      assert {:ok, [%Device{id: 1, udid: "UDID-COALESCED"}]} = Monitor.subscribe(monitor, tag)

      # Sending the remainder of Attached(2) completes the trailing partial frame
      assert :ok = FakeTransport.peer_send(endpoint, attach2_p2)
      assert_receive {^tag, {:attached, %Device{id: 2, udid: "UDID-SPLIT"}}}, 5_000
      assert {:ok, devices} = Monitor.devices(monitor)
      assert Enum.sort(Enum.map(devices, & &1.id)) == [1, 2]

      _ = peer
    end

    test "surfaces non-zero Listen Result and closes socket when await_listen?: true" do
      Process.flag(:trap_exit, true)

      # 1. Mux codec rejection with detail preserved
      {:ok, ep1} = FakeTransport.start_link(notify: self())

      spawn_link(fn ->
        assert {:ok, _listen} = FakeTransport.peer_recv(ep1, 5_000)
        assert :ok = FakeTransport.peer_send(ep1, mux_frame!(1, result_payload(1)))
      end)

      assert {:error, %Error{reason: :usbmux_error, detail: :bad_command}} =
               Monitor.start_link(
                 transport: FakeTransport,
                 codec: Mux,
                 endpoint: ep1,
                 await_listen?: true,
                 stop_on_close?: true,
                 timeout: 2_000
               )

      assert_receive {:fake_transport_connected, id1}, 5_000
      assert_receive {:fake_transport_closed, ^id1}, 5_000

      # 2. TupleCodec rejection with :bad_version
      {:ok, ep2} = FakeTransport.start_link(notify: self())

      spawn_link(fn ->
        assert {:ok, _listen} = FakeTransport.peer_recv(ep2, 5_000)

        assert :ok =
                 FakeTransport.peer_send(
                   ep2,
                   {:tuple_frame, %{tag: 1, payload: result_payload(5)}}
                 )
      end)

      assert {:error, %Error{reason: :usbmux_error, detail: :bad_version}} =
               Monitor.start_link(
                 transport: FakeTransport,
                 codec: TupleCodec,
                 endpoint: ep2,
                 await_listen?: true,
                 stop_on_close?: true,
                 timeout: 2_000
               )

      assert_receive {:fake_transport_connected, id2}, 5_000
      assert_receive {:fake_transport_closed, ^id2}, 5_000

      # 3. Coalesced Result(1) followed by a malformed frame surfaces :usbmux_error first
      {:ok, ep3} = FakeTransport.start_link(notify: self())

      bad_small_header =
        <<4::unsigned-little-32, 1::unsigned-little-32, 8::unsigned-little-32,
          0::unsigned-little-32>>

      spawn_link(fn ->
        assert {:ok, _listen} = FakeTransport.peer_recv(ep3, 5_000)

        assert :ok =
                 FakeTransport.peer_send(
                   ep3,
                   mux_frame!(1, result_payload(1)) <> bad_small_header
                 )
      end)

      assert {:error, %Error{reason: :usbmux_error, detail: :bad_command}} =
               Monitor.start_link(
                 transport: FakeTransport,
                 codec: Mux,
                 endpoint: ep3,
                 await_listen?: true,
                 timeout: 2_000
               )

      assert_receive {:fake_transport_connected, id3}, 5_000
      assert_receive {:fake_transport_closed, ^id3}, 5_000

      # 4. Coalesced Result(0) followed by a malformed frame surfaces :invalid_frame
      {:ok, ep4} = FakeTransport.start_link(notify: self())

      spawn_link(fn ->
        assert {:ok, _listen} = FakeTransport.peer_recv(ep4, 5_000)

        assert :ok =
                 FakeTransport.peer_send(
                   ep4,
                   mux_frame!(1, result_payload(0)) <> bad_small_header
                 )
      end)

      assert {:error, %Error{reason: :invalid_frame, detail: :size_too_small}} =
               Monitor.start_link(
                 transport: FakeTransport,
                 codec: Mux,
                 endpoint: ep4,
                 await_listen?: true,
                 timeout: 2_000
               )

      assert_receive {:fake_transport_connected, id4}, 5_000
      assert_receive {:fake_transport_closed, ^id4}, 5_000
    end

    test "surfaces unexpected Listen reply, early close, transport error, and timeout cleanly" do
      Process.flag(:trap_exit, true)

      # 1. Unexpected Listen response (Attached before Result)
      {:ok, ep1} = FakeTransport.start_link(notify: self())

      spawn_link(fn ->
        assert {:ok, _listen} = FakeTransport.peer_recv(ep1, 5_000)

        assert :ok =
                 FakeTransport.peer_send(ep1, mux_frame!(0, attached_payload(1, "UDID-EARLY")))
      end)

      assert {:error, %Error{reason: :invalid_frame, detail: :unexpected_listen_response}} =
               Monitor.start_link(
                 transport: FakeTransport,
                 codec: Mux,
                 endpoint: ep1,
                 await_listen?: true,
                 timeout: 2_000
               )

      assert_receive {:fake_transport_connected, id1}, 5_000
      assert_receive {:fake_transport_closed, ^id1}, 5_000

      # 2. Peer closes socket before sending Result
      {:ok, ep2} = FakeTransport.start_link(notify: self())

      spawn_link(fn ->
        assert {:ok, _listen} = FakeTransport.peer_recv(ep2, 5_000)
        assert :ok = FakeTransport.peer_close(ep2)
      end)

      assert {:error, %Error{reason: :closed}} =
               Monitor.start_link(
                 transport: FakeTransport,
                 codec: Mux,
                 endpoint: ep2,
                 await_listen?: true,
                 timeout: 2_000
               )

      assert_receive {:fake_transport_connected, _id2}, 5_000

      # 3. Transport error before Result
      {:ok, ep3} = FakeTransport.start_link(notify: self())

      spawn_link(fn ->
        assert {:ok, _listen} = FakeTransport.peer_recv(ep3, 5_000)
        assert :ok = FakeTransport.peer_error(ep3, :econnreset)
      end)

      assert {:error, %Error{reason: :transport_error, detail: :econnreset}} =
               Monitor.start_link(
                 transport: FakeTransport,
                 codec: Mux,
                 endpoint: ep3,
                 await_listen?: true,
                 timeout: 2_000
               )

      assert_receive {:fake_transport_connected, _id3}, 5_000

      # 4. Stalled peer times out cleanly and closes socket
      {:ok, ep4} = FakeTransport.start_link(notify: self())

      assert {:error, %Error{reason: :timeout}} =
               Monitor.start_link(
                 transport: FakeTransport,
                 codec: Mux,
                 endpoint: ep4,
                 await_listen?: true,
                 timeout: 50
               )

      assert_receive {:fake_transport_connected, id4}, 5_000
      assert_receive {:fake_transport_closed, ^id4}, 5_000

      # 5. Slow trickle of partial bytes respects overall deadline instead of resetting timeout
      {:ok, ep5} = FakeTransport.start_link(notify: self())
      ack = mux_frame!(1, result_payload(0))

      trickler =
        spawn(fn ->
          case FakeTransport.peer_recv(ep5, 1_000) do
            {:ok, _listen} ->
              # Send 1 byte every 25 ms; overall 80 ms deadline must expire before full frame arrives
              Enum.each(0..10, fn idx ->
                byte = binary_part(ack, idx, 1)
                _ = FakeTransport.peer_send(ep5, byte)
                Process.sleep(25)
              end)

            _ ->
              :ok
          end
        end)

      on_exit(fn -> Process.exit(trickler, :kill) end)

      assert {:error, %Error{reason: :timeout}} =
               Monitor.start_link(
                 transport: FakeTransport,
                 codec: Mux,
                 endpoint: ep5,
                 await_listen?: true,
                 timeout: 80
               )

      assert_receive {:fake_transport_connected, id5}, 5_000
      assert_receive {:fake_transport_closed, ^id5}, 5_000
    end

    test "supports lazy connect/2 with await_listen?: true for both success and rejection" do
      Process.flag(:trap_exit, true)

      # 1. Success transitions :idle -> :listening directly
      {:ok, ep1} = FakeTransport.start_link()

      {:ok, m1} =
        Monitor.start_link(
          transport: FakeTransport,
          codec: TupleCodec,
          await_listen?: true,
          timeout: 2_000
        )

      on_exit(fn -> if Process.alive?(m1), do: GenServer.stop(m1) end)

      spawn_link(fn ->
        assert {:ok, _listen} = FakeTransport.peer_recv(ep1, 5_000)

        assert :ok =
                 FakeTransport.peer_send(
                   ep1,
                   {:tuple_frame, %{tag: 1, payload: result_payload(0)}}
                 )
      end)

      assert :ok = Monitor.connect(m1, ep1)
      assert :sys.get_state(m1).phase == :listening
      assert {:ok, []} = Monitor.devices(m1)

      # 2. Rejection with stop_on_close?: false returns :usbmux_error and stays in :closed
      {:ok, ep2} = FakeTransport.start_link()

      {:ok, m2} =
        Monitor.start_link(
          transport: FakeTransport,
          codec: TupleCodec,
          await_listen?: true,
          stop_on_close?: false,
          timeout: 2_000
        )

      on_exit(fn -> if Process.alive?(m2), do: GenServer.stop(m2) end)

      spawn_link(fn ->
        assert {:ok, _listen} = FakeTransport.peer_recv(ep2, 5_000)

        assert :ok =
                 FakeTransport.peer_send(
                   ep2,
                   {:tuple_frame, %{tag: 1, payload: result_payload(1)}}
                 )
      end)

      assert {:error, %Error{reason: :usbmux_error, detail: :bad_command}} =
               Monitor.connect(m2, ep2)

      assert Process.alive?(m2)
      assert {:error, %Error{reason: :usbmux_error, detail: :bad_command}} = Monitor.devices(m2)

      # 3. Rejection with stop_on_close?: true replies :usbmux_error and stops with {:shutdown, err}
      {:ok, ep3} = FakeTransport.start_link()

      {:ok, m3} =
        Monitor.start_link(
          transport: FakeTransport,
          codec: TupleCodec,
          await_listen?: true,
          stop_on_close?: true,
          timeout: 2_000
        )

      ref3 = Process.monitor(m3)

      spawn_link(fn ->
        assert {:ok, _listen} = FakeTransport.peer_recv(ep3, 5_000)

        assert :ok =
                 FakeTransport.peer_send(
                   ep3,
                   {:tuple_frame, %{tag: 1, payload: result_payload(1)}}
                 )
      end)

      assert {:error, %Error{reason: :usbmux_error, detail: :bad_command}} =
               Monitor.connect(m3, ep3)

      assert_receive {:DOWN, ^ref3, :process, ^m3,
                      {:shutdown, %Error{reason: :usbmux_error, detail: :bad_command}}},
                     5_000

      assert_receive {:EXIT, ^m3,
                      {:shutdown, %Error{reason: :usbmux_error, detail: :bad_command}}},
                     5_000
    end

    test "normalizes GenServer.start_link timeout into %Cordial.Error{reason: :timeout} when transport ignores recv timeout" do
      assert {:error, %Error{reason: :timeout}} =
               Monitor.start_link(
                 transport: HangingRecvTransport,
                 codec: Mux,
                 endpoint: :ignored,
                 await_listen?: true,
                 timeout: 10
               )
    end
  end

  defp wait_until(pred), do: Sync.wait_until(pred)
end
