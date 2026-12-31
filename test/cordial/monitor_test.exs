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
      mon_ref = Process.monitor(monitor)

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

      monitor_ref = Process.monitor(monitor)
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

      monitor_ref = Process.monitor(monitor)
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
end
