defmodule Cordial.MonitorTest do
  use ExUnit.Case, async: true

  alias Cordial.{Device, Error, Monitor}
  alias Cordial.Test.MockUsbmuxd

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
      assert {:ok, [%Device{id: 1}]} = Monitor.subscribe(monitor_name, tag)

      second = %{id: 2, udid: "UDID-SECOND", connection_type: "Network", product_id: 4777}
      :ok = MockUsbmuxd.attach_device(mock, second)

      assert_receive {^tag,
                      {:attached, %Device{id: 2, udid: "UDID-SECOND", connection_type: :network}}},
                     5_000

      refute_receive {^tag, {:attached, %Device{id: 2}}}, 50

      assert {:ok, devices} = Monitor.devices(monitor_name)
      assert Enum.sort(Enum.map(devices, & &1.udid)) == ["UDID-INITIAL", "UDID-SECOND"]

      # Detach delivers the full %Device{} record including :udid
      :ok = MockUsbmuxd.detach_device(mock, 2)

      assert_receive {^tag,
                      {:detached, %Device{id: 2, udid: "UDID-SECOND", connection_type: :network}}},
                     5_000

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
      missing = Path.join("/tmp", "cordial_missing_#{System.unique_integer([:positive])}.sock")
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
  end
end
