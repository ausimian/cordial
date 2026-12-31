defmodule Cordial.ApplicationMonitorTest do
  # Mutates `:cordial` application env and restarts `:cordial`, so this suite
  # must run synchronously after all async tests complete.
  use ExUnit.Case, async: false

  alias Cordial.Application, as: CordialApp
  alias Cordial.{Device, Error, Monitor}
  alias Cordial.Test.{MockUsbmuxd, Sync}

  describe "monitor_children/1 config normalization" do
    test "returns empty list for false and nil" do
      assert CordialApp.monitor_children(false) == []
      assert CordialApp.monitor_children(nil) == []
    end

    test "defaults name and retry_initial?: true for true and keyword lists" do
      assert [{Monitor, name: Monitor, reconnect: [retry_initial?: true]}] =
               CordialApp.monitor_children(true)

      assert [{Monitor, opts}] = CordialApp.monitor_children([])
      assert opts[:name] == Monitor
      assert opts[:reconnect] == [retry_initial?: true]

      assert [{Monitor, opts2}] = CordialApp.monitor_children(reconnect: true)
      assert opts2[:name] == Monitor
      assert opts2[:reconnect] == [retry_initial?: true]

      assert [{Monitor, opts3}] =
               CordialApp.monitor_children(
                 name: :custom_mon,
                 reconnect: [initial_delay: 50, max_delay: 500]
               )

      assert opts3[:name] == :custom_mon
      assert opts3[:reconnect][:retry_initial?] == true
      assert opts3[:reconnect][:initial_delay] == 50
      assert opts3[:reconnect][:max_delay] == 500
    end

    test "preserves explicit retry_initial?: false and reconnect: false" do
      assert [{Monitor, opts1}] =
               CordialApp.monitor_children(reconnect: [retry_initial?: false])

      assert opts1[:reconnect][:retry_initial?] == false

      assert [{Monitor, opts2}] = CordialApp.monitor_children(reconnect: false)
      assert opts2[:reconnect] == false
    end

    test "raises ArgumentError on invalid :monitor config" do
      for bad <- [:enabled, 123, "yes", [:bad], [reconnect: :bad], [unknown: true]] do
        assert_raise ArgumentError, fn -> CordialApp.monitor_children(bad) end
      end
    end
  end

  describe "Cordial.Application opt-in :monitor startup" do
    test "starts Cordial.Monitor.Supervisor under Cordial.Supervisor and serves default-target arities" do
      path = Sync.temp_socket_path("cordial_app_monitor")
      ep = {:local, path}
      orig = Application.get_env(:cordial, :monitor, :__unset__)

      on_exit(fn ->
        _ = Application.stop(:cordial)

        case orig do
          :__unset__ -> Application.delete_env(:cordial, :monitor)
          val -> Application.put_env(:cordial, :monitor, val)
        end

        {:ok, _} = Application.ensure_all_started(:cordial)
      end)

      # Start :cordial BEFORE usbmuxd is even listening — retry_initial?: true defaults on!
      :ok = Application.stop(:cordial)

      Application.put_env(:cordial, :monitor,
        endpoint: ep,
        reconnect: [initial_delay: 20, max_delay: 80, jitter: 0.0]
      )

      assert {:ok, _} = Application.ensure_all_started(:cordial)

      # Cordial.Supervisor has Syslog.Supervisor and Cordial.Monitor (Monitor.Supervisor)
      sup_child_ids =
        Cordial.Supervisor
        |> Supervisor.which_children()
        |> Enum.map(&elem(&1, 0))

      assert Cordial.Syslog.Supervisor in sup_child_ids
      assert Cordial.Monitor in sup_child_ids

      # Convenience default-target arities work immediately while reconnecting
      tag = make_ref()
      assert {:ok, []} = Monitor.subscribe(tag)
      assert_receive {^tag, {:disconnected, %Error{}}}, 5_000
      assert {:error, %Error{reason: :disconnected}} = Monitor.devices()

      # Start mock usbmuxd -> automatically connects, emits :reconnected and initial device
      {:ok, mock} =
        MockUsbmuxd.start_link(
          path: path,
          devices: [%{id: 1, udid: "UDID-APP-1", connection_type: "USB"}]
        )

      on_exit(fn -> MockUsbmuxd.stop(mock) end)

      assert_receive {^tag, :reconnected}, 5_000
      assert_receive {^tag, {:attached, %Device{id: 1, udid: "UDID-APP-1"}}}, 5_000
      assert {:ok, [%Device{id: 1, udid: "UDID-APP-1"}]} = Monitor.devices()

      assert :ok = Monitor.unsubscribe(tag)
    end
  end
end
