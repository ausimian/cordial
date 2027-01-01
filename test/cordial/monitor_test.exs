defmodule Cordial.MonitorTest do
  use ExUnit.Case, async: true

  alias Cordial.{Device, Error, Monitor}
  alias Cordial.Test.{MockUsbmuxd, Sync}

  defp start_mock(opts) do
    {:ok, mock} = MockUsbmuxd.start_link(opts)
    on_exit(fn -> MockUsbmuxd.stop(mock) end)
    {mock, MockUsbmuxd.endpoint(mock)}
  end

  describe "supervision and hotplug notifications" do
    test "runs under a caller's supervision tree and broadcasts attach/detach with full %Device{}" do
      initial = %{id: 1, udid: "UDID-INITIAL", connection_type: "USB", product_id: 4776}
      {mock, ep} = start_mock(devices: [initial])

      monitor_name = :"cordial_monitor_#{System.unique_integer([:positive])}"

      _monitor = start_supervised!({Monitor, name: monitor_name, endpoint: ep})

      # Subscribe with a caller-supplied reference tag
      tag = make_ref()
      assert {:ok, initial_snapshot} = Monitor.subscribe(monitor_name, tag)

      # Wait for initial device if Listen stream raced slightly after subscribe
      unless Enum.any?(initial_snapshot, &(&1.udid == "UDID-INITIAL")) do
        assert_receive {^tag, {:attached, %Device{id: 1, udid: "UDID-INITIAL"}}}, 5_000
      end

      assert {:ok, [%Device{id: 1, udid: "UDID-INITIAL", connection_type: :usb}]} =
               Monitor.devices(monitor_name)

      # Duplicate subscribe for same {pid, tag} is idempotent (only 1 notification delivered)
      assert {:ok, [first]} = Monitor.subscribe(monitor_name, tag)
      assert {:ok, ^first} = Cordial.device("UDID-INITIAL", endpoint: ep)

      second = %{id: 2, udid: "UDID-SECOND", connection_type: "Network", product_id: 4777}
      :ok = MockUsbmuxd.attach_device(mock, second)

      assert_receive {^tag,
                      {:attached,
                       %Device{id: 2, udid: "UDID-SECOND", connection_type: :network} =
                         second_device}},
                     5_000

      assert second_device.origin == first.origin
      assert {:ok, conn} = Cordial.Lockdown.connect(second_device)
      assert :ok = Cordial.Lockdown.close(conn)

      refute_receive {^tag, {:attached, %Device{id: 2}}}, 50

      assert {:ok, devices} = Monitor.devices(monitor_name)
      assert second_device in devices
      assert Enum.sort(Enum.map(devices, & &1.udid)) == ["UDID-INITIAL", "UDID-SECOND"]

      # Detach delivers the full %Device{} record including :udid
      :ok = MockUsbmuxd.detach_device(mock, 2)

      assert_receive {^tag, {:detached, ^second_device}}, 5_000

      assert {:ok, [%Device{id: 1, udid: "UDID-INITIAL"}]} = Monitor.devices(monitor_name)

      # Unsubscribe stops future notifications and is idempotent
      assert :ok == Monitor.unsubscribe(monitor_name, tag)
      assert :ok == Monitor.unsubscribe(monitor_name, tag)

      :ok = MockUsbmuxd.detach_device(mock, 1)
      refute_receive {^tag, {:detached, _}}, 100
    end

    test "cleans up subscriptions automatically when subscriber exits" do
      {mock, ep} = start_mock(devices: [])
      {:ok, monitor} = Monitor.start_link(endpoint: ep)
      on_exit(fn -> Monitor.stop(monitor) end)

      parent = self()

      sub =
        spawn(fn ->
          {:ok, []} = Monitor.subscribe(monitor, :temp_tag)
          send(parent, :subscribed)
          receive do: (:exit_now -> :ok)
        end)

      assert_receive :subscribed, 5_000
      mon = Process.monitor(sub)
      send(sub, :exit_now)
      assert_receive {:DOWN, ^mon, :process, ^sub, :normal}, 5_000

      # Subscribe an observer and trigger an event to synchronize deterministically
      obs_tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(monitor, obs_tag)

      :ok = MockUsbmuxd.attach_device(mock, %{id: 9, udid: "UDID-9", connection_type: "USB"})
      assert_receive {^obs_tag, {:attached, %Device{id: 9, udid: "UDID-9"}}}, 5_000
      assert {:ok, [%Device{id: 9, udid: "UDID-9"}]} = Monitor.devices(monitor)
    end

    test "returns structured %Cordial.Error{} on connect failure or stopped monitor" do
      missing = Sync.temp_socket_path("cordial_missing")
      Process.flag(:trap_exit, true)

      assert {:error, %Error{reason: :transport_error}} =
               Monitor.start_link(endpoint: {:local, missing})

      {_mock, ep} = start_mock(devices: [])
      {:ok, monitor} = Monitor.start_link(endpoint: ep)
      assert :ok == Monitor.stop(monitor)
      assert :ok == Monitor.stop(monitor)

      assert {:error, %Error{reason: :closed}} = Monitor.devices(monitor)
      assert {:error, %Error{reason: :closed}} = Monitor.subscribe(monitor, :tag)
      assert :ok == Monitor.unsubscribe(monitor, :tag)
    end

    test "stop/2 stops a {:global, name}-registered monitor on a standalone node" do
      refute Node.alive?()
      {_mock, ep} = start_mock(devices: [])
      name = {:global, :"cordial_global_monitor_#{System.unique_integer([:positive])}"}

      {:ok, monitor} = Monitor.start_link(endpoint: ep, name: name)
      mon = Process.monitor(monitor)

      assert :ok == Monitor.stop(name)
      assert_receive {:DOWN, ^mon, :process, ^monitor, :normal}, 5_000
      assert :ok == Monitor.stop(name)
    end

    test "stops cleanly under supervision during a usbmuxd outage without taking down sibling children" do
      path = Sync.temp_socket_path("cordial_outage_mock")
      {:ok, mock} = MockUsbmuxd.start_link(path: path, devices: [])
      on_exit(fn -> MockUsbmuxd.stop(mock) end)
      ep = MockUsbmuxd.endpoint(mock)

      monitor_name = :"cordial_supervised_monitor_#{System.unique_integer([:positive])}"
      sibling_name = :"cordial_sibling_agent_#{System.unique_integer([:positive])}"

      sup =
        start_supervised!(%{
          id: {:test_sup, monitor_name},
          start:
            {Supervisor, :start_link,
             [
               [
                 %{
                   id: sibling_name,
                   start: {Agent, :start_link, [fn -> :alive end, [name: sibling_name]]}
                 },
                 {Monitor, name: monitor_name, endpoint: ep}
               ],
               [strategy: :one_for_one, max_restarts: 2, max_seconds: 5]
             ]},
          type: :supervisor
        })

      old_pid = Process.whereis(monitor_name)
      sibling_pid = Process.whereis(sibling_name)
      assert is_pid(old_pid)
      assert is_pid(sibling_pid)
      old_ref = Process.monitor(old_pid)

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(monitor_name, tag)

      # Synchronize that Listen stream is registered before simulating a full outage
      dev1 = %{id: 10, udid: "UDID-10", connection_type: "USB"}
      :ok = MockUsbmuxd.attach_device(mock, dev1)
      assert_receive {^tag, {:attached, %Device{id: 10, udid: "UDID-10"}}}, 5_000

      # Stop mock usbmuxd completely so the socket path disappears (extended outage)
      :ok = MockUsbmuxd.stop(mock)

      # Event-only subscriber observes terminal closure once, and old worker stops cleanly
      assert_receive {^tag, :closed}, 5_000

      assert_receive {:DOWN, ^old_ref, :process, ^old_pid, {:shutdown, %Error{reason: :closed}}},
                     5_000

      refute_receive {^tag, _}, 50

      # Because child_spec uses restart: :transient, the outage does not trigger a
      # restart storm or take down the supervisor or unrelated sibling children.
      assert Process.alive?(sup)
      assert Process.whereis(sibling_name) == sibling_pid
      assert Agent.get(sibling_name, & &1) == :alive
      assert Process.whereis(monitor_name) == nil
      assert {:error, %Error{reason: :closed}} = Monitor.devices(monitor_name)

      # Once usbmuxd returns, explicit restart_child recovers cleanly
      {:ok, recovered_mock} = MockUsbmuxd.start_link(path: path, devices: [dev1])
      on_exit(fn -> MockUsbmuxd.stop(recovered_mock) end)

      assert {:ok, new_pid} = Supervisor.restart_child(sup, monitor_name)
      assert is_pid(new_pid)
      assert new_pid != old_pid

      new_tag = make_ref()
      assert {:ok, snap} = Monitor.subscribe(monitor_name, new_tag)

      unless Enum.any?(snap, &(&1.udid == "UDID-10")) do
        assert_receive {^new_tag, {:attached, %Device{id: 10, udid: "UDID-10"}}}, 5_000
      end

      dev2 = %{id: 11, udid: "UDID-11", connection_type: "USB"}
      :ok = MockUsbmuxd.attach_device(recovered_mock, dev2)
      assert_receive {^new_tag, {:attached, %Device{id: 11, udid: "UDID-11"}}}, 5_000
    end

    test "notifies active subscribers with :closed on orderly Supervisor.terminate_child/2" do
      {mock, ep} = start_mock(devices: [])
      monitor_name = :"cordial_term_monitor_#{System.unique_integer([:positive])}"

      sup =
        start_supervised!(%{
          id: {:test_sup, monitor_name},
          start:
            {Supervisor, :start_link,
             [[{Monitor, name: monitor_name, endpoint: ep}], [strategy: :one_for_one]]},
          type: :supervisor
        })

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(monitor_name, tag)

      :ok = MockUsbmuxd.attach_device(mock, %{id: 12, udid: "UDID-12", connection_type: "USB"})
      assert_receive {^tag, {:attached, %Device{id: 12, udid: "UDID-12"}}}, 5_000

      assert :ok = Supervisor.terminate_child(sup, monitor_name)
      assert_receive {^tag, :closed}, 5_000
      refute_receive {^tag, _}, 50
    end

    test "direct start_link keeps non-trapping linked caller alive and delivers :closed on disconnect" do
      {mock, ep} = start_mock(devices: [])
      {:ok, monitor} = Monitor.start_link(endpoint: ep)
      on_exit(fn -> Monitor.stop(monitor) end)

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(monitor, tag)

      :ok = MockUsbmuxd.attach_device(mock, %{id: 20, udid: "UDID-20", connection_type: "USB"})
      assert_receive {^tag, {:attached, %Device{id: 20, udid: "UDID-20"}}}, 5_000

      :ok = MockUsbmuxd.stop(mock)

      assert_receive {^tag, :closed}, 5_000
      assert Process.alive?(monitor)
      assert {:error, %Error{reason: :closed}} = Monitor.devices(monitor)
    end

    test "direct start_link supports opting into stop_on_close?: true" do
      Process.flag(:trap_exit, true)
      {mock, ep} = start_mock(devices: [])
      {:ok, monitor} = Monitor.start_link(endpoint: ep, stop_on_close?: true)

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(monitor, tag)
      mon_ref = Sync.monitor_registered(monitor)

      :ok = MockUsbmuxd.attach_device(mock, %{id: 21, udid: "UDID-21", connection_type: "USB"})
      assert_receive {^tag, {:attached, %Device{id: 21, udid: "UDID-21"}}}, 5_000

      :ok = MockUsbmuxd.stop(mock)

      assert_receive {^tag, :closed}, 5_000

      assert_receive {:DOWN, ^mon_ref, :process, ^monitor, {:shutdown, %Error{reason: :closed}}},
                     5_000

      assert_receive {:EXIT, ^monitor, {:shutdown, %Error{reason: :closed}}}, 5_000
      assert {:error, %Error{reason: :closed}} = Monitor.devices(monitor)
    end

    test "supervised child_spec supports stop_on_close?: false opt-out" do
      {mock, ep} = start_mock(devices: [])
      monitor_name = :"cordial_optout_monitor_#{System.unique_integer([:positive])}"

      _sup =
        start_supervised!(%{
          id: {:test_sup, monitor_name},
          start:
            {Supervisor, :start_link,
             [
               [{Monitor, name: monitor_name, endpoint: ep, stop_on_close?: false}],
               [strategy: :one_for_one]
             ]},
          type: :supervisor
        })

      monitor = Process.whereis(monitor_name)
      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(monitor_name, tag)

      :ok = MockUsbmuxd.attach_device(mock, %{id: 30, udid: "UDID-30", connection_type: "USB"})
      assert_receive {^tag, {:attached, %Device{id: 30, udid: "UDID-30"}}}, 5_000

      :ok = MockUsbmuxd.disconnect_listeners(mock)

      assert_receive {^tag, :closed}, 5_000
      assert Process.alive?(monitor)
      assert {:error, %Error{reason: :closed}} = Monitor.devices(monitor_name)
    end

    test "supervised child_spec with stop_on_close?: false still notifies subscribers on Supervisor.terminate_child/2" do
      {mock, ep} = start_mock(devices: [])
      monitor_name = :"cordial_optout_term_monitor_#{System.unique_integer([:positive])}"

      sup =
        start_supervised!(%{
          id: {:test_sup, monitor_name},
          start:
            {Supervisor, :start_link,
             [
               [{Monitor, name: monitor_name, endpoint: ep, stop_on_close?: false}],
               [strategy: :one_for_one]
             ]},
          type: :supervisor
        })

      monitor = Process.whereis(monitor_name)
      assert {:trap_exit, true} = Process.info(monitor, :trap_exit)

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(monitor_name, tag)

      :ok = MockUsbmuxd.attach_device(mock, %{id: 31, udid: "UDID-31", connection_type: "USB"})
      assert_receive {^tag, {:attached, %Device{id: 31, udid: "UDID-31"}}}, 5_000

      assert :ok = Supervisor.terminate_child(sup, monitor_name)
      assert_receive {^tag, :closed}, 5_000
      refute_receive {^tag, _}, 50
    end

    test "supervised monitor notifies active subscribers with :closed on Supervisor.stop/1" do
      {mock, ep} = start_mock(devices: [])
      monitor_name = :"cordial_sup_stop_monitor_#{System.unique_integer([:positive])}"

      {:ok, sup} =
        Supervisor.start_link(
          [{Monitor, name: monitor_name, endpoint: ep}],
          strategy: :one_for_one
        )

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(monitor_name, tag)

      :ok = MockUsbmuxd.attach_device(mock, %{id: 32, udid: "UDID-32", connection_type: "USB"})
      assert_receive {^tag, {:attached, %Device{id: 32, udid: "UDID-32"}}}, 5_000

      assert :ok = Supervisor.stop(sup)
      assert_receive {^tag, :closed}, 5_000
      refute_receive {^tag, _}, 50
    end

    test "direct start_link from a short-lived Task stays alive after the Task exits normally" do
      {mock, ep} = start_mock(devices: [])

      task = Task.async(fn -> Monitor.start_link(endpoint: ep) end)
      assert {:ok, monitor} = Task.await(task, 5_000)
      on_exit(fn -> Monitor.stop(monitor) end)

      Sync.wait_until(fn ->
        assert Process.alive?(monitor)
        {:links, links} = Process.info(monitor, :links)
        not Process.alive?(task.pid) and task.pid not in links
      end)

      assert {:trap_exit, false} = Process.info(monitor, :trap_exit)
      assert {:ok, []} = Monitor.devices(monitor)

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(monitor, tag)

      :ok = MockUsbmuxd.attach_device(mock, %{id: 40, udid: "UDID-40", connection_type: "USB"})
      assert_receive {^tag, {:attached, %Device{id: 40, udid: "UDID-40"}}}, 5_000
      assert {:ok, [%Device{id: 40, udid: "UDID-40"}]} = Monitor.devices(monitor)
    end

    test "direct start_link with stop_on_close?: true from a short-lived Task stays alive after normal exit" do
      {mock, ep} = start_mock(devices: [])

      task = Task.async(fn -> Monitor.start_link(endpoint: ep, stop_on_close?: true) end)
      assert {:ok, monitor} = Task.await(task, 5_000)
      on_exit(fn -> Monitor.stop(monitor) end)
      monitor_ref = Process.monitor(monitor)

      Sync.wait_until(fn ->
        assert Process.alive?(monitor)
        {:links, links} = Process.info(monitor, :links)
        not Process.alive?(task.pid) and task.pid not in links
      end)

      assert {:trap_exit, false} = Process.info(monitor, :trap_exit)
      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(monitor, tag)

      :ok = MockUsbmuxd.attach_device(mock, %{id: 41, udid: "UDID-41", connection_type: "USB"})
      assert_receive {^tag, {:attached, %Device{id: 41, udid: "UDID-41"}}}, 5_000

      :ok = MockUsbmuxd.stop(mock)
      assert_receive {^tag, :closed}, 5_000

      assert_receive {:DOWN, ^monitor_ref, :process, ^monitor,
                      {:shutdown, %Error{reason: :closed}}},
                     5_000
    end

    test "direct start_link terminates without notifying subscribers on abnormal exit of a linked process" do
      {mock, ep} = start_mock(devices: [])

      task = Task.async(fn -> Monitor.start_link(endpoint: ep) end)
      assert {:ok, monitor} = Task.await(task, 5_000)
      on_exit(fn -> Monitor.stop(monitor) end)

      Sync.wait_until(fn ->
        assert Process.alive?(monitor)
        {:links, links} = Process.info(monitor, :links)
        not Process.alive?(task.pid) and task.pid not in links
      end)

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(monitor, tag)

      :ok = MockUsbmuxd.attach_device(mock, %{id: 42, udid: "UDID-42", connection_type: "USB"})
      assert_receive {^tag, {:attached, %Device{id: 42, udid: "UDID-42"}}}, 5_000

      monitor_ref = Sync.monitor_registered(monitor)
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
      refute_receive {^tag, :closed}, 50
    end

    test "direct start_link supports opting into trap_exit?: true for custom supervisor shutdown" do
      {mock, ep} = start_mock(devices: [])
      parent = self()

      fake_sup =
        spawn(fn ->
          {:ok, monitor} = Monitor.start_link(endpoint: ep, trap_exit?: true)
          send(parent, {:started, monitor})

          receive do
            :shutdown_child -> Process.exit(monitor, :shutdown)
          end
        end)

      assert_receive {:started, monitor}, 5_000
      on_exit(fn -> Monitor.stop(monitor) end)
      assert {:trap_exit, true} = Process.info(monitor, :trap_exit)

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(monitor, tag)

      :ok = MockUsbmuxd.attach_device(mock, %{id: 43, udid: "UDID-43", connection_type: "USB"})
      assert_receive {^tag, {:attached, %Device{id: 43, udid: "UDID-43"}}}, 5_000

      monitor_ref = Sync.monitor_registered(monitor)
      send(fake_sup, :shutdown_child)

      assert_receive {^tag, :closed}, 5_000
      assert_receive {:DOWN, ^monitor_ref, :process, ^monitor, :shutdown}, 5_000
    end

    test "child_spec preserves explicit trap_exit?: false and first-value duplicate-key precedence" do
      {_mock, ep} = start_mock(devices: [])

      spec = Monitor.child_spec(endpoint: ep, trap_exit?: false)
      assert %{start: {Monitor, :start_link, [start_opts]}} = spec
      assert Keyword.get(start_opts, :trap_exit?) == false
      assert Keyword.get(start_opts, :stop_on_close?) == true

      dup_spec = Monitor.child_spec(endpoint: ep, trap_exit?: false, trap_exit?: true)
      assert %{start: {Monitor, :start_link, [dup_opts]}} = dup_spec
      assert Keyword.get(dup_opts, :trap_exit?) == false

      monitor_name = :"cordial_no_trap_monitor_#{System.unique_integer([:positive])}"

      sup =
        start_supervised!(%{
          id: {:test_sup, monitor_name},
          start:
            {Supervisor, :start_link,
             [
               [{Monitor, name: monitor_name, endpoint: ep, trap_exit?: false}],
               [strategy: :one_for_one]
             ]},
          type: :supervisor
        })

      monitor = Process.whereis(monitor_name)
      assert {:trap_exit, false} = Process.info(monitor, :trap_exit)

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(monitor_name, tag)

      assert :ok = Supervisor.terminate_child(sup, monitor_name)
      refute_receive {^tag, :closed}, 50
    end
  end

  describe "startup Listen handshake and rejection preservation" do
    test "surfaces usbmuxd Listen rejection directly on supervised start_link and start_child" do
      Process.flag(:trap_exit, true)
      {_mock, ep} = start_mock(listen_handler: {:reject, 1})
      monitor_name = :"cordial_reject_sup_#{System.unique_integer([:positive])}"

      # 1. Supervisor.start_link surfaces the exact :usbmux_error instead of reporting {:ok, sup}
      assert {:error,
              {:shutdown,
               {:failed_to_start_child, ^monitor_name,
                %Error{reason: :usbmux_error, detail: :bad_command}}}} =
               Supervisor.start_link(
                 [{Monitor, name: monitor_name, endpoint: ep}],
                 strategy: :one_for_one
               )

      assert Process.whereis(monitor_name) == nil

      # 2. Supervisor.start_child surfaces the exact :usbmux_error directly
      sup =
        start_supervised!(%{
          id: {:reject_sup, monitor_name},
          start: {Supervisor, :start_link, [[], [strategy: :one_for_one]]},
          type: :supervisor
        })

      assert {:error, {%Error{reason: :usbmux_error, detail: :bad_command}, _child}} =
               Supervisor.start_child(sup, {Monitor, name: monitor_name, endpoint: ep})

      assert Process.whereis(monitor_name) == nil
    end

    test "surfaces usbmuxd Listen rejection on Supervisor.restart_child after a prior outage" do
      path = Sync.temp_socket_path("cordial_restart_reject_mock")
      {:ok, mock} = MockUsbmuxd.start_link(path: path, devices: [])
      on_exit(fn -> MockUsbmuxd.stop(mock) end)
      ep = MockUsbmuxd.endpoint(mock)

      monitor_name = :"cordial_restart_reject_#{System.unique_integer([:positive])}"

      sup =
        start_supervised!(%{
          id: {:restart_reject_sup, monitor_name},
          start:
            {Supervisor, :start_link,
             [[{Monitor, name: monitor_name, endpoint: ep}], [strategy: :one_for_one]]},
          type: :supervisor
        })

      old_pid = Process.whereis(monitor_name)
      old_ref = Sync.monitor_registered(old_pid)

      :ok = MockUsbmuxd.stop(mock)

      assert_receive {:DOWN, ^old_ref, :process, ^old_pid, {:shutdown, %Error{reason: :closed}}},
                     5_000

      # Restart usbmuxd in a mode that rejects Listen with :bad_version (5)
      {:ok, rejecting_mock} = MockUsbmuxd.start_link(path: path, listen_handler: {:reject, 5})
      on_exit(fn -> MockUsbmuxd.stop(rejecting_mock) end)

      assert {:error, %Error{reason: :usbmux_error, detail: :bad_version}} =
               Supervisor.restart_child(sup, monitor_name)

      assert Process.whereis(monitor_name) == nil
    end

    test "surfaces usbmuxd Listen rejection on direct start_link with either stop_on_close? setting" do
      # Non-trapping linked caller exits with %Error{reason: :usbmux_error, detail: :bad_command}
      {_mock, ep} = start_mock(listen_handler: {:reject, 1})

      {caller, caller_ref} =
        spawn_monitor(fn ->
          Monitor.start_link(endpoint: ep)
        end)

      assert_receive {:DOWN, ^caller_ref, :process, ^caller,
                      %Error{reason: :usbmux_error, detail: :bad_command}},
                     5_000

      # Exit-trapping caller receives {:error, %Error{...}} directly for either stop_on_close? setting
      Process.flag(:trap_exit, true)

      assert {:error, %Error{reason: :usbmux_error, detail: :bad_command}} =
               Monitor.start_link(endpoint: ep)

      assert {:error, %Error{reason: :usbmux_error, detail: :bad_command}} =
               Monitor.start_link(endpoint: ep, stop_on_close?: true)
    end

    test "fails supervised startup promptly on Listen timeout, early close, or malformed reply" do
      monitor_name = :"cordial_startup_fail_#{System.unique_integer([:positive])}"

      sup =
        start_supervised!(%{
          id: {:startup_fail_sup, monitor_name},
          start: {Supervisor, :start_link, [[], [strategy: :one_for_one]]},
          type: :supervisor
        })

      # 1. Stalled usbmuxd does not hang supervisor boot
      {_stall_mock, stall_ep} = start_mock(listen_handler: :stall)

      assert {:error, {%Error{reason: :timeout}, _child}} =
               Supervisor.start_child(
                 sup,
                 {Monitor, name: :"#{monitor_name}_stall", endpoint: stall_ep, timeout: 100}
               )

      # 2. Peer closes socket before sending Listen Result
      {_close_mock, close_ep} = start_mock(listen_handler: :close)

      assert {:error, {%Error{reason: :closed}, _child}} =
               Supervisor.start_child(
                 sup,
                 {Monitor, name: :"#{monitor_name}_close", endpoint: close_ep}
               )

      # 3. Malformed frame before Listen Result
      bad_handler = fn sock, _tag ->
        bad_small_header =
          <<4::unsigned-little-32, 1::unsigned-little-32, 8::unsigned-little-32,
            0::unsigned-little-32>>

        :ok = :gen_tcp.send(sock, bad_small_header)
      end

      {_bad_mock, bad_ep} = start_mock(listen_handler: bad_handler)

      assert {:error, {%Error{reason: :invalid_frame, detail: :size_too_small}, _child}} =
               Supervisor.start_child(
                 sup,
                 {Monitor, name: :"#{monitor_name}_bad", endpoint: bad_ep}
               )
    end

    test "preserves initial Attached devices coalesced with Listen Result 0 and receives later hotplug events" do
      initial = %{id: 1, udid: "UDID-INITIAL-COALESCED", connection_type: "USB", product_id: 4776}

      {mock, ep} =
        start_mock(devices: [initial], listen_handler: {:coalesce_initial, [initial]})

      monitor_name = :"cordial_coalesced_#{System.unique_integer([:positive])}"
      _monitor = start_supervised!({Monitor, name: monitor_name, endpoint: ep})

      tag = make_ref()
      assert {:ok, snapshot} = Monitor.subscribe(monitor_name, tag)

      unless Enum.any?(snapshot, &(&1.udid == "UDID-INITIAL-COALESCED")) do
        assert_receive {^tag, {:attached, %Device{id: 1, udid: "UDID-INITIAL-COALESCED"}}}, 5_000
      end

      assert {:ok, [%Device{id: 1, udid: "UDID-INITIAL-COALESCED"}]} =
               Monitor.devices(monitor_name)

      second = %{id: 2, udid: "UDID-LATER", connection_type: "USB", product_id: 4777}
      :ok = MockUsbmuxd.attach_device(mock, second)

      assert_receive {^tag, {:attached, %Device{id: 2, udid: "UDID-LATER"}}}, 5_000
    end
  end

  describe "opt-in reconnection and device reconciliation across usbmuxd restarts" do
    test "explicit reconnect: false preserves one-shot behavior" do
      {mock, ep} = start_mock(devices: [])
      {:ok, monitor} = Monitor.start_link(endpoint: ep, reconnect: false)
      on_exit(fn -> Monitor.stop(monitor) end)

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(monitor, tag)
      :ok = MockUsbmuxd.stop(mock)

      assert_receive {^tag, :closed}, 5_000
      assert {:error, %Error{reason: :closed}} = Monitor.devices(monitor)
    end

    test "reconciles retained, moved, removed, new, reused-ID (#142), dual USB/network, and coalesced + delayed devices across daemon restart" do
      path = Sync.temp_socket_path("cordial_reconcile_mock")

      initial_devices = [
        %{id: 1, udid: "UDID-RETAINED-SAME", connection_type: "USB", product_id: 4776},
        %{id: 2, udid: "UDID-RETAINED-MOVED", connection_type: "USB", product_id: 4776},
        %{id: 3, udid: "UDID-REMOVED", connection_type: "USB", product_id: 4776},
        %{id: 4, udid: "UDID-REUSED-OLD", connection_type: "USB", product_id: 4776},
        %{id: 5, udid: "UDID-DUAL", connection_type: "USB", product_id: 4776},
        %{id: 6, udid: "UDID-DUAL", connection_type: "Network", product_id: 4776}
      ]

      {:ok, mock1} =
        MockUsbmuxd.start_link(
          path: path,
          devices: initial_devices,
          listen_handler: {:coalesce_initial, initial_devices}
        )

      on_exit(fn -> MockUsbmuxd.stop(mock1) end)
      ep = MockUsbmuxd.endpoint(mock1)

      monitor_name = :"cordial_reconcile_mon_#{System.unique_integer([:positive])}"
      sibling_name = :"cordial_reconcile_sib_#{System.unique_integer([:positive])}"

      sup =
        start_supervised!(%{
          id: {:reconcile_sup, monitor_name},
          start:
            {Supervisor, :start_link,
             [
               [
                 %{
                   id: sibling_name,
                   start: {Agent, :start_link, [fn -> :alive end, [name: sibling_name]]}
                 },
                 {Monitor,
                  name: monitor_name,
                  endpoint: ep,
                  reconnect: [initial_delay: 15, max_delay: 60, jitter: 0.0]}
               ],
               # Strict restart budget proves reconnection never triggers supervisor restart storms
               [strategy: :one_for_one, max_restarts: 1, max_seconds: 5]
             ]},
          type: :supervisor
        })

      sibling_pid = Process.whereis(sibling_name)
      coord_pid = Process.whereis(monitor_name)

      tag = make_ref()
      assert {:ok, snap1} = Monitor.subscribe(monitor_name, tag)
      assert length(snap1) == 6

      # Stop mock1 to simulate usbmuxd crash/restart
      :ok = MockUsbmuxd.stop(mock1)

      assert_receive {^tag, {:disconnected, %Error{reason: :closed}}}, 5_000
      # No synthetic :detached events emitted on disconnect
      refute_receive {^tag, {:detached, _}}, 50
      # Stale attachments are never returned during outage
      assert {:error, %Error{reason: :disconnected}} = Monitor.devices(monitor_name)

      # Restart usbmuxd at the same socket path with coalesced devices (out of ID order to verify sorting!)
      coalesced_after = [
        # Dual USB + Network for same UDID with new IDs
        %{id: 21, udid: "UDID-DUAL", connection_type: "Network", product_id: 4776},
        %{id: 20, udid: "UDID-DUAL", connection_type: "USB", product_id: 4776},
        # Reused numeric ID 4 now belongs to a completely different UDID (#142)!
        %{id: 4, udid: "UDID-REUSED-NEW", connection_type: "USB", product_id: 4777},
        # Retained device moved to a new numeric ID
        %{id: 12, udid: "UDID-RETAINED-MOVED", connection_type: "USB", product_id: 4776},
        # Retained device keeping same ID 1
        %{id: 1, udid: "UDID-RETAINED-SAME", connection_type: "USB", product_id: 4776}
      ]

      {:ok, mock2} =
        MockUsbmuxd.start_link(
          path: path,
          devices: coalesced_after,
          listen_handler: {:coalesce_initial, coalesced_after}
        )

      on_exit(fn -> MockUsbmuxd.stop(mock2) end)

      # Subscriber observes :reconnected strictly BEFORE coalesced devices sorted by id (FIFO order)
      events =
        for _ <- 1..6 do
          receive do
            {^tag, event} -> event
          after
            5_000 -> flunk("timed out waiting for reconciliation event")
          end
        end

      assert [
               :reconnected,
               {:attached, %Device{id: 1, udid: "UDID-RETAINED-SAME"}},
               {:attached, %Device{id: 4, udid: "UDID-REUSED-NEW"}},
               {:attached, %Device{id: 12, udid: "UDID-RETAINED-MOVED"}},
               {:attached, %Device{id: 20, udid: "UDID-DUAL", connection_type: :usb}},
               {:attached, %Device{id: 21, udid: "UDID-DUAL", connection_type: :network}}
             ] = events

      # Delayed Attached frame arriving after Listen Result 0 (does not assume Result 0 ends snapshot)
      delayed = %{id: 30, udid: "UDID-DELAYED-NEW", connection_type: "USB", product_id: 4778}
      :ok = MockUsbmuxd.attach_device(mock2, delayed)
      assert_receive {^tag, {:attached, %Device{id: 30, udid: "UDID-DELAYED-NEW"}}}, 5_000

      # Final reconciled snapshot matches post-restart state with zero stale entries
      assert {:ok, final_devices} = Monitor.devices(monitor_name)

      summary =
        final_devices
        |> Enum.map(&{&1.id, &1.udid, &1.connection_type})
        |> Enum.sort()

      assert summary == [
               {1, "UDID-RETAINED-SAME", :usb},
               {4, "UDID-REUSED-NEW", :usb},
               {12, "UDID-RETAINED-MOVED", :usb},
               {20, "UDID-DUAL", :usb},
               {21, "UDID-DUAL", :network},
               {30, "UDID-DELAYED-NEW", :usb}
             ]

      # Coordinator PID, supervisor, and sibling remained completely stable (zero restart storms)
      assert Process.alive?(sup)
      assert Process.whereis(monitor_name) == coord_pid
      assert Process.whereis(sibling_name) == sibling_pid
    end

    test "retry_initial?: false fails startup on missing endpoint or Listen rejection; retry_initial?: true starts and connects later" do
      missing = Sync.temp_socket_path("cordial_retry_initial_mock")
      missing_ep = {:local, missing}

      sup =
        start_supervised!(%{
          id: {:retry_initial_sup, make_ref()},
          start: {Supervisor, :start_link, [[], [strategy: :one_for_one]]},
          type: :supervisor
        })

      # 1. retry_initial?: false (default) fails startup on missing socket
      name_fail = :"cordial_retry_false_#{System.unique_integer([:positive])}"

      assert {:error, {%Error{reason: :transport_error}, _child}} =
               Supervisor.start_child(
                 sup,
                 {Monitor, name: name_fail, endpoint: missing_ep, reconnect: true}
               )

      assert Process.whereis(name_fail) == nil

      # 2. retry_initial?: false preserves exact Listen rejection :usbmux_error
      {_reject_mock, reject_ep} = start_mock(listen_handler: {:reject, 1})
      name_reject = :"cordial_retry_reject_#{System.unique_integer([:positive])}"

      assert {:error, {%Error{reason: :usbmux_error, detail: :bad_command}, _child}} =
               Supervisor.start_child(
                 sup,
                 {Monitor, name: name_reject, endpoint: reject_ep, reconnect: true}
               )

      # 3. retry_initial?: true starts immediately even when socket does not yet exist
      name_ok = :"cordial_retry_true_#{System.unique_integer([:positive])}"

      assert {:ok, _mon_sup} =
               Supervisor.start_child(
                 sup,
                 {Monitor,
                  name: name_ok,
                  endpoint: missing_ep,
                  reconnect: [
                    initial_delay: 15,
                    max_delay: 60,
                    jitter: 0.0,
                    retry_initial?: true
                  ]}
               )

      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(name_ok, tag)
      assert_receive {^tag, {:disconnected, %Error{}}}, 5_000
      assert {:error, %Error{reason: :disconnected}} = Monitor.devices(name_ok)

      # Now start MockUsbmuxd at that path -> reconnects automatically!
      {:ok, mock} =
        MockUsbmuxd.start_link(
          path: missing,
          devices: [%{id: 7, udid: "UDID-LATE-START", connection_type: "USB"}]
        )

      on_exit(fn -> MockUsbmuxd.stop(mock) end)

      assert_receive {^tag, :reconnected}, 5_000
      assert_receive {^tag, {:attached, %Device{id: 7, udid: "UDID-LATE-START"}}}, 5_000
      assert {:ok, [%Device{id: 7, udid: "UDID-LATE-START"}]} = Monitor.devices(name_ok)
    end
  end
end
