defmodule Cordial.Server.MonitorTest do
  use ExUnit.Case, async: true

  alias Cordial.Codec.Mux
  alias Cordial.{Device, Error, Worker}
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

    test "demonitors live startup subscribers immediately on Listen rejection and startup peer drop" do
      parent = self()

      # 1. Non-zero Listen rejection while :starting demonitors live subscribers
      # before any subscriber exits.
      {:ok, ep1} = FakeTransport.start_link()
      {:ok, m1} = Monitor.start_link(transport: FakeTransport, codec: TupleCodec, endpoint: ep1)
      assert {:ok, _} = FakeTransport.peer_recv(ep1, 5_000)

      assert {:ok, []} = Monitor.subscribe(m1, :reject_self)

      sub1 =
        spawn_link(fn ->
          {:ok, []} = Monitor.subscribe(m1, :reject_other)
          send(parent, {:sub1_subscribed, self()})

          receive do
            {:reject_other, event} -> send(parent, {:sub1_event, event})
          end

          receive do
            :release -> :ok
          end
        end)

      assert_receive {:sub1_subscribed, ^sub1}, 5_000
      assert {:monitors, monitors_before_reject} = Process.info(m1, :monitors)
      assert {:process, self()} in monitors_before_reject
      assert {:process, sub1} in monitors_before_reject

      assert :ok =
               FakeTransport.peer_send(ep1, {:tuple_frame, %{tag: 1, payload: result_payload(1)}})

      assert_receive {:reject_self,
                      {:error, %Error{reason: :usbmux_error, detail: :bad_command}}},
                     5_000

      assert_receive {:sub1_event, {:error, %Error{reason: :usbmux_error, detail: :bad_command}}},
                     5_000

      assert {:error, %Error{reason: :usbmux_error, detail: :bad_command}} = Monitor.devices(m1)
      assert :sys.get_state(m1).phase == :closed
      assert :sys.get_state(m1).subscribers == []
      assert Process.alive?(sub1)
      assert {:monitors, []} = Process.info(m1, :monitors)
      refute_receive {:reject_self, _}, 20

      sub1_ref = Process.monitor(sub1)
      send(sub1, :release)
      assert_receive {:DOWN, ^sub1_ref, :process, ^sub1, :normal}, 5_000
      assert :ok = GenServer.stop(m1)

      # 2. Peer drop while :starting demonitors live subscribers before exit.
      {:ok, ep2} = FakeTransport.start_link()
      {:ok, m2} = Monitor.start_link(transport: FakeTransport, codec: TupleCodec, endpoint: ep2)
      assert {:ok, _} = FakeTransport.peer_recv(ep2, 5_000)

      assert {:ok, []} = Monitor.subscribe(m2, :drop_self)

      sub2 =
        spawn_link(fn ->
          {:ok, []} = Monitor.subscribe(m2, :drop_other)
          send(parent, {:sub2_subscribed, self()})

          receive do
            {:drop_other, event} -> send(parent, {:sub2_event, event})
          end

          receive do
            :release -> :ok
          end
        end)

      assert_receive {:sub2_subscribed, ^sub2}, 5_000
      assert {:monitors, monitors_before_drop} = Process.info(m2, :monitors)
      assert {:process, self()} in monitors_before_drop
      assert {:process, sub2} in monitors_before_drop

      assert :ok = FakeTransport.peer_close(ep2)

      assert_receive {:drop_self, :closed}, 5_000
      assert_receive {:sub2_event, :closed}, 5_000

      assert {:error, %Error{reason: :closed}} = Monitor.devices(m2)
      assert :sys.get_state(m2).phase == :closed
      assert :sys.get_state(m2).subscribers == []
      assert Process.alive?(sub2)
      assert {:monitors, []} = Process.info(m2, :monitors)
      refute_receive {:drop_self, _}, 20

      sub2_ref = Process.monitor(sub2)
      send(sub2, :release)
      assert_receive {:DOWN, ^sub2_ref, :process, ^sub2, :normal}, 5_000
      assert :ok = GenServer.stop(m2)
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
      ref1 = Sync.monitor_registered(m1)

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
      ref2 = Sync.monitor_registered(m2)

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
      on_exit(fn -> stop_monitor(monitor) end)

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
      on_exit(fn -> stop_monitor(monitor) end)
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
      on_exit(fn -> stop_monitor(monitor) end)

      wait_until(fn ->
        assert Process.alive?(monitor)
        {:links, links} = Process.info(monitor, :links)
        not Process.alive?(task.pid) and task.pid not in links
      end)

      assert {:ok, _} = FakeTransport.peer_recv(ep, 5_000)

      assert :ok =
               FakeTransport.peer_send(ep, {:tuple_frame, %{tag: 1, payload: result_payload(0)}})

      assert {:ok, []} = Monitor.subscribe(monitor, :link_tag)
      monitor_ref = Sync.monitor_registered(monitor)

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
      on_exit(fn -> stop_monitor(monitor) end)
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
      monitor_ref = Sync.monitor_registered(monitor)
      send(fake_sup, :shutdown_child)

      assert_receive {:shutdown_tag, :closed}, 5_000
      assert_receive {:fake_transport_closed, ^id}, 5_000
      assert_receive {:DOWN, ^monitor_ref, :process, ^monitor, :shutdown}, 5_000
    end
  end

  defmodule ScriptedRecvTransport do
    @behaviour Cordial.Transport

    # Deterministic scripted transport backed by an Agent holding:
    #   %{
    #     chunks: [binary() | {:delay, non_neg_integer(), binary()}],
    #     connect_delay_ms: non_neg_integer(),
    #     send_delay_ms: non_neg_integer(),
    #     notify: pid() | nil
    #   }
    # Records the exact timeout budgets passed to connect/2, send/3, and recv/3
    # and delivers scripted recv chunks one call at a time so fragmentation and
    # shared-deadline behaviour are exercised deterministically.

    @impl true
    def connect(agent, timeout) do
      cfg = Agent.get(agent, & &1)
      notify(cfg.notify, {:scripted_timeout, :connect, timeout})
      if cfg.connect_delay_ms > 0, do: Process.sleep(cfg.connect_delay_ms)
      {:ok, {:scripted_sock, agent}}
    end

    @impl true
    def send({:scripted_sock, agent}, payload, timeout) do
      cfg = Agent.get(agent, & &1)
      notify(cfg.notify, {:scripted_timeout, :send, timeout})
      notify(cfg.notify, {:scripted_sent, payload})
      if cfg.send_delay_ms > 0, do: Process.sleep(cfg.send_delay_ms)
      :ok
    end

    @impl true
    def recv({:scripted_sock, agent}, 0, timeout) do
      {notify_pid, next} =
        Agent.get_and_update(agent, fn cfg ->
          case cfg.chunks do
            [head | rest] -> {{cfg.notify, head}, %{cfg | chunks: rest}}
            [] -> {{cfg.notify, {:error, :timeout}}, cfg}
          end
        end)

      notify(notify_pid, {:scripted_timeout, :recv, timeout})

      case next do
        {:delay, ms, data} ->
          if is_integer(timeout) and ms > timeout do
            Process.sleep(timeout)
            {:error, :timeout}
          else
            Process.sleep(ms)
            {:ok, data}
          end

        {:error, :timeout} ->
          {:error, :timeout}

        data ->
          {:ok, data}
      end
    end

    @impl true
    def setopts({:scripted_sock, _agent}, active: :once), do: :ok

    @impl true
    def controlling_process({:scripted_sock, _agent}, _pid), do: :ok

    @impl true
    def upgrade_tls(_sock, _creds, _timeout), do: {:error, :unsupported}

    @impl true
    def close({:scripted_sock, agent}) do
      cfg = Agent.get(agent, & &1)
      notify(cfg.notify, :scripted_closed)
      :ok
    end

    @impl true
    def handle_msg({:scripted_msg, sock, {:data, data}}, sock), do: {:data, data}
    def handle_msg(_msg, _sock), do: :ignore

    defp notify(nil, _msg), do: :ok
    defp notify(pid, msg), do: Kernel.send(pid, msg)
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

    test "deterministically awaits fragmented Result 0, applies coalesced Attached, preserves trailing partial frames, and shares one shrinking budget" do
      ack = mux_frame!(1, result_payload(0))
      attach1 = mux_frame!(0, attached_payload(1, "UDID-COALESCED"))
      attach2 = mux_frame!(0, attached_payload(2, "UDID-SPLIT"))

      <<ack_p1::binary-size(10), ack_p2::binary>> = ack
      <<attach2_p1::binary-size(9), attach2_p2::binary>> = attach2

      test_pid = self()

      {:ok, agent} =
        Agent.start_link(fn ->
          %{
            chunks: [{:delay, 25, ack_p1}, {:delay, 25, ack_p2 <> attach1 <> attach2_p1}],
            connect_delay_ms: 25,
            send_delay_ms: 25,
            notify: test_pid
          }
        end)

      assert {:ok, monitor} =
               Monitor.start_link(
                 transport: ScriptedRecvTransport,
                 codec: Mux,
                 endpoint: agent,
                 await_listen?: true,
                 timeout: 2_000
               )

      on_exit(fn -> stop_monitor(monitor) end)

      # Verify outbound Listen and that connect, send, and both recv calls shared one shrinking budget
      assert_receive {:scripted_timeout, :connect, t_connect}, 5_000
      assert_receive {:scripted_timeout, :send, t_send}, 5_000
      assert_receive {:scripted_sent, listen_bin}, 5_000

      assert {:ok, %{tag: 1, payload: %{"MessageType" => "Listen"}}} =
               MuxFrame.decode_plist(listen_bin)

      assert_receive {:scripted_timeout, :recv, t_recv1}, 5_000
      assert_receive {:scripted_timeout, :recv, t_recv2}, 5_000

      assert t_connect <= 2_000
      assert t_send < t_connect
      assert t_recv1 < t_send
      assert t_recv2 < t_recv1

      # Monitor is already :listening and has applied coalesced Attached(1)
      assert :sys.get_state(monitor).phase == :listening
      assert {:ok, [%Device{id: 1, udid: "UDID-COALESCED"}]} = Monitor.devices(monitor)

      tag = make_ref()
      assert {:ok, [%Device{id: 1, udid: "UDID-COALESCED"}]} = Monitor.subscribe(monitor, tag)

      # Delivering the remainder of Attached(2) completes the trailing partial frame
      Kernel.send(monitor, {:scripted_msg, {:scripted_sock, agent}, {:data, attach2_p2}})
      assert_receive {^tag, {:attached, %Device{id: 2, udid: "UDID-SPLIT"}}}, 5_000
      assert {:ok, devices} = Monitor.devices(monitor)
      assert Enum.sort(Enum.map(devices, & &1.id)) == [1, 2]
    end

    test "surfaces non-zero Listen Result and closes socket when await_listen?: true" do
      Process.flag(:trap_exit, true)

      # 1. Mux codec rejection with detail preserved
      {:ok, ep1} = FakeTransport.start_link(notify: self())

      peer1 =
        Task.async(fn ->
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

      assert :ok = Task.await(peer1, 5_000)
      assert_receive {:fake_transport_connected, id1}, 5_000
      assert_receive {:fake_transport_closed, ^id1}, 5_000

      # 2. TupleCodec rejection with :bad_version
      {:ok, ep2} = FakeTransport.start_link(notify: self())

      peer2 =
        Task.async(fn ->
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

      assert :ok = Task.await(peer2, 5_000)
      assert_receive {:fake_transport_connected, id2}, 5_000
      assert_receive {:fake_transport_closed, ^id2}, 5_000

      # 3. Coalesced Result(1) followed by a malformed frame surfaces :usbmux_error first
      {:ok, ep3} = FakeTransport.start_link(notify: self())

      bad_small_header =
        <<4::unsigned-little-32, 1::unsigned-little-32, 8::unsigned-little-32,
          0::unsigned-little-32>>

      peer3 =
        Task.async(fn ->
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

      assert :ok = Task.await(peer3, 5_000)
      assert_receive {:fake_transport_connected, id3}, 5_000
      assert_receive {:fake_transport_closed, ^id3}, 5_000

      # 4. Coalesced Result(0) followed by a malformed frame surfaces :invalid_frame
      {:ok, ep4} = FakeTransport.start_link(notify: self())

      peer4 =
        Task.async(fn ->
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

      assert :ok = Task.await(peer4, 5_000)
      assert_receive {:fake_transport_connected, id4}, 5_000
      assert_receive {:fake_transport_closed, ^id4}, 5_000
    end

    test "surfaces unexpected Listen reply, early close, transport error, and timeout cleanly" do
      Process.flag(:trap_exit, true)

      # 1. Unexpected Listen response (Attached before Result)
      {:ok, ep1} = FakeTransport.start_link(notify: self())

      peer1 =
        Task.async(fn ->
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

      assert :ok = Task.await(peer1, 5_000)
      assert_receive {:fake_transport_connected, id1}, 5_000
      assert_receive {:fake_transport_closed, ^id1}, 5_000

      # 2. Peer closes socket before sending Result
      {:ok, ep2} = FakeTransport.start_link(notify: self())

      peer2 =
        Task.async(fn ->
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

      assert :ok = Task.await(peer2, 5_000)
      assert_receive {:fake_transport_connected, _id2}, 5_000

      # 3. Transport error before Result
      {:ok, ep3} = FakeTransport.start_link(notify: self())

      peer3 =
        Task.async(fn ->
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

      assert :ok = Task.await(peer3, 5_000)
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

      # 5. Slow trickle that DOES complete the full Result(0) frame after the
      # overall 80 ms deadline (each gap 25 ms < 80 ms): a buggy per-recv reset
      # would succeed with {:ok, pid}, while an overall deadline fails :timeout.
      ack = mux_frame!(1, result_payload(0))
      chunk_size = div(byte_size(ack), 6)

      trickle_chunks =
        for i <- 0..5 do
          start = i * chunk_size
          len = if i == 5, do: byte_size(ack) - start, else: chunk_size
          {:delay, 25, binary_part(ack, start, len)}
        end

      test_pid = self()

      {:ok, trickle_agent} =
        Agent.start_link(fn ->
          %{
            chunks: trickle_chunks,
            connect_delay_ms: 0,
            send_delay_ms: 0,
            notify: test_pid
          }
        end)

      assert {:error, %Error{reason: :timeout}} =
               Monitor.start_link(
                 transport: ScriptedRecvTransport,
                 codec: Mux,
                 endpoint: trickle_agent,
                 await_listen?: true,
                 timeout: 80
               )

      assert_receive :scripted_closed, 5_000

      # 5b. Partial chunk returned after deadline has already expired hits
      # deadline_expired?/1 immediately instead of calling recv/3 again.
      <<ack_head::binary-size(8), ack_tail::binary>> = ack

      {:ok, expired_agent} =
        Agent.start_link(fn ->
          %{
            chunks: [ack_head, ack_tail],
            connect_delay_ms: 40,
            send_delay_ms: 0,
            notify: test_pid
          }
        end)

      assert {:error, %Error{reason: :timeout}} =
               Monitor.start_link(
                 transport: ScriptedRecvTransport,
                 codec: Mux,
                 endpoint: expired_agent,
                 await_listen?: true,
                 timeout: 20
               )

      assert_receive :scripted_closed, 5_000
      # Second chunk was never consumed because deadline_expired?/1 stopped the loop
      assert Agent.get(expired_agent, & &1.chunks) == [ack_tail]

      # 5c. Async path (await_listen?: false) passes :timeout to connect/2 and
      # preserves :infinity on send/3.
      async_pid = self()

      {:ok, async_agent} =
        Agent.start_link(fn ->
          %{
            chunks: [],
            connect_delay_ms: 0,
            send_delay_ms: 0,
            notify: async_pid
          }
        end)

      assert {:ok, async_monitor} =
               Monitor.start_link(
                 transport: ScriptedRecvTransport,
                 codec: Mux,
                 endpoint: async_agent,
                 await_listen?: false,
                 timeout: 1_234
               )

      on_exit(fn -> stop_monitor(async_monitor) end)
      assert_receive {:scripted_timeout, :connect, 1_234}, 5_000
      assert_receive {:scripted_timeout, :send, :infinity}, 5_000
      assert :sys.get_state(async_monitor).phase == :starting

      # 6. timeout: 0 fails immediately when peer has not replied yet
      {:ok, ep6} = FakeTransport.start_link(notify: self())

      assert {:error, %Error{reason: :timeout}} =
               Monitor.start_link(
                 transport: FakeTransport,
                 codec: Mux,
                 endpoint: ep6,
                 await_listen?: true,
                 timeout: 0
               )

      assert_receive {:fake_transport_connected, id6}, 5_000
      assert_receive {:fake_transport_closed, ^id6}, 5_000

      # 7. timeout: :infinity waits without deadline and succeeds once Result 0 arrives
      {:ok, ep7} = FakeTransport.start_link()

      peer7 =
        Task.async(fn ->
          assert {:ok, _listen} = FakeTransport.peer_recv(ep7, 5_000)
          Process.sleep(30)
          assert :ok = FakeTransport.peer_send(ep7, mux_frame!(1, result_payload(0)))
        end)

      assert {:ok, m7} =
               Monitor.start_link(
                 transport: FakeTransport,
                 codec: Mux,
                 endpoint: ep7,
                 await_listen?: true,
                 timeout: :infinity
               )

      on_exit(fn -> stop_monitor(m7) end)
      assert :ok = Task.await(peer7, 5_000)
      assert :sys.get_state(m7).phase == :listening
    end

    test "supports lazy connect/3 with await_listen?: true for success, rejection, and timeout" do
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

      on_exit(fn -> stop_monitor(m1) end)

      peer1 =
        Task.async(fn ->
          assert {:ok, _listen} = FakeTransport.peer_recv(ep1, 5_000)

          assert :ok =
                   FakeTransport.peer_send(
                     ep1,
                     {:tuple_frame, %{tag: 1, payload: result_payload(0)}}
                   )
        end)

      assert :ok = Monitor.connect(m1, ep1)
      assert :ok = Task.await(peer1, 5_000)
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

      on_exit(fn -> stop_monitor(m2) end)

      peer2 =
        Task.async(fn ->
          assert {:ok, _listen} = FakeTransport.peer_recv(ep2, 5_000)

          assert :ok =
                   FakeTransport.peer_send(
                     ep2,
                     {:tuple_frame, %{tag: 1, payload: result_payload(1)}}
                   )
        end)

      assert {:error, %Error{reason: :usbmux_error, detail: :bad_command}} =
               Monitor.connect(m2, ep2)

      assert :ok = Task.await(peer2, 5_000)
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

      peer3 =
        Task.async(fn ->
          assert {:ok, _listen} = FakeTransport.peer_recv(ep3, 5_000)

          assert :ok =
                   FakeTransport.peer_send(
                     ep3,
                     {:tuple_frame, %{tag: 1, payload: result_payload(1)}}
                   )
        end)

      assert {:error, %Error{reason: :usbmux_error, detail: :bad_command}} =
               Monitor.connect(m3, ep3)

      assert :ok = Task.await(peer3, 5_000)

      assert_receive {:DOWN, ^ref3, :process, ^m3,
                      {:shutdown, %Error{reason: :usbmux_error, detail: :bad_command}}},
                     5_000

      assert_receive {:EXIT, ^m3,
                      {:shutdown, %Error{reason: :usbmux_error, detail: :bad_command}}},
                     5_000

      # 4. Timeout with server budget smaller than default call timeout honors
      # state.timeout and returns {:error, %Error{reason: :timeout}}
      {:ok, ep4} = FakeTransport.start_link()

      {:ok, m4} =
        Monitor.start_link(
          transport: FakeTransport,
          codec: TupleCodec,
          await_listen?: true,
          stop_on_close?: false,
          timeout: 50
        )

      on_exit(fn -> stop_monitor(m4) end)

      assert {:error, %Error{reason: :timeout}} = Monitor.connect(m4, ep4)
      assert Process.alive?(m4)
      assert {:error, %Error{reason: :timeout}} = Monitor.devices(m4)

      # 5. Timeout with matching server & call budgets returns {:error, %Error{reason: :timeout}}
      # instead of exiting the caller with {:timeout, {GenServer, :call, _}}
      {:ok, ep5} = FakeTransport.start_link()

      {:ok, m5} =
        Monitor.start_link(
          transport: FakeTransport,
          codec: TupleCodec,
          await_listen?: true,
          stop_on_close?: true,
          timeout: 50
        )

      ref5 = Process.monitor(m5)

      assert {:error, %Error{reason: :timeout}} = Monitor.connect(m5, ep5, 50)

      assert_receive {:DOWN, ^ref5, :process, ^m5, {:shutdown, %Error{reason: :timeout}}}, 5_000
      assert_receive {:EXIT, ^m5, {:shutdown, %Error{reason: :timeout}}}, 5_000

      # 6. Invalid connect/3 timeouts raise in the caller and leave the server untouched in :idle
      {:ok, ep6} = FakeTransport.start_link()

      {:ok, m6} =
        Monitor.start_link(
          transport: FakeTransport,
          codec: TupleCodec,
          await_listen?: true,
          timeout: 2_000
        )

      on_exit(fn -> stop_monitor(m6) end)

      assert_raise FunctionClauseError, fn -> Monitor.connect(m6, ep6, -1) end
      assert_raise FunctionClauseError, fn -> Monitor.connect(m6, ep6, :soon) end
      assert Process.alive?(m6)
      assert :sys.get_state(m6).phase == :idle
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

  describe "asynchronous startup connect (:connect_notify)" do
    test "returns immediately from start_link and notifies caller on Listen Result 0" do
      {:ok, ep} = FakeTransport.start_link()
      ref = make_ref()

      {:ok, m} =
        Monitor.start_link(
          transport: FakeTransport,
          codec: Mux,
          endpoint: ep,
          await_listen?: true,
          connect_notify: {self(), ref}
        )

      on_exit(fn -> stop_monitor(m) end)

      assert {:ok, _listen} = FakeTransport.peer_recv(ep, 5_000)

      coalesced =
        mux_frame!(1, result_payload(0)) <>
          mux_frame!(0, attached_payload(1, "UDID-ASYNC"))

      assert :ok = FakeTransport.peer_send(ep, coalesced)
      assert_receive {^ref, :connected}, 5_000

      assert {:ok, [%Device{id: 1, udid: "UDID-ASYNC"}]} = Monitor.subscribe(m, :sub)

      assert :ok = FakeTransport.peer_send(ep, mux_frame!(0, detached_payload(1)))
      assert_receive {:sub, {:detached, %Device{id: 1, udid: "UDID-ASYNC"}}}, 5_000
    end

    test "notifies caller on connect error and honors stop_on_close?" do
      Process.flag(:trap_exit, true)
      {:ok, ep1} = FakeTransport.start_link(connect_result: {:error, :econnrefused})
      ref1 = make_ref()

      {:ok, m1} =
        Monitor.start_link(
          transport: FakeTransport,
          codec: TupleCodec,
          endpoint: ep1,
          await_listen?: true,
          stop_on_close?: false,
          connect_notify: {self(), ref1}
        )

      on_exit(fn -> stop_monitor(m1) end)

      assert_receive {^ref1,
                      {:connect_error, %Error{reason: :transport_error, detail: :econnrefused}}},
                     5_000

      assert Process.alive?(m1)

      assert {:error, %Error{reason: :transport_error, detail: :econnrefused}} =
               Monitor.devices(m1)

      {:ok, ep2} = FakeTransport.start_link(connect_result: {:error, :econnrefused})
      ref2 = make_ref()

      {:ok, m2} =
        Monitor.start_link(
          transport: FakeTransport,
          codec: TupleCodec,
          endpoint: ep2,
          await_listen?: true,
          stop_on_close?: true,
          connect_notify: {self(), ref2}
        )

      mon2 = Process.monitor(m2)

      assert_receive {^ref2,
                      {:connect_error, %Error{reason: :transport_error, detail: :econnrefused}}},
                     5_000

      assert_receive {:DOWN, ^mon2, :process, ^m2,
                      {:shutdown, %Error{reason: :transport_error, detail: :econnrefused}}},
                     5_000
    end

    test "rejects invalid :connect_notify options" do
      Process.flag(:trap_exit, true)

      assert {:error, %Error{reason: :invalid_option, detail: {:connect_notify, :bad}}} =
               Monitor.start_link(
                 transport: FakeTransport,
                 codec: TupleCodec,
                 endpoint: :ep,
                 connect_notify: :bad
               )

      ref = make_ref()

      assert {:error, %Error{reason: :invalid_option, detail: {:connect_notify, {_, ^ref}}}} =
               Monitor.start_link(
                 transport: FakeTransport,
                 codec: TupleCodec,
                 connect_notify: {self(), ref}
               )
    end
  end

  # Also catches `{:shutdown, reason}` exits during `:sys.terminate` (e.g.
  # `stop_on_close?: true` monitors), which `Worker.gone?/1` does not unwrap.
  defp stop_monitor(pid) do
    Worker.stop(pid, fn -> GenServer.stop(pid) end)
  catch
    :exit, {{{:shutdown, _}, {:sys, :terminate, _}}, {GenServer, :stop, _}} -> :ok
  end

  defp wait_until(pred), do: Sync.wait_until(pred)
end
