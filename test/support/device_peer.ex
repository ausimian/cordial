defmodule Cordial.Test.DevicePeer do
  @moduledoc false

  alias Cordial.{Channel, Lockdown, Monitor}

  # Run inside a disposable peer so the test VM never changes its distribution
  # state. Only this peer knows how to resolve the daemon's hostname.
  def open(port) do
    :ok = :inet_db.set_lookup([:file])
    :ok = :inet_db.add_host({127, 0, 0, 1}, [~c"usbmuxd.test"])
    endpoint = {:tcp, "usbmuxd.test", port}
    false = Node.alive?()
    {:ok, [device]} = Cordial.devices(endpoint: endpoint)
    {:ok, monitor} = Monitor.start_link(endpoint: endpoint)
    {:ok, snapshot} = Monitor.subscribe(monitor, :devices)
    attachment = attached(snapshot)

    {:ok, _} = Node.start(:"cordial_owner@127.0.0.1", :longnames)
    {:ok, channel} = Cordial.open_service(device, "test")
    :ok = Channel.close(channel)
    {:ok, conn} = Lockdown.open(attachment, name: :lockdown)
    :ok = Lockdown.start_session(conn)
    {:ok, "Mock iPhone"} = Lockdown.get_value(conn, key: "DeviceName")
    {device, attachment, conn}
  end

  defp attached([device]), do: device

  defp attached([]) do
    receive do
      {:devices, {:attached, device}} -> device
    after
      5_000 -> raise "missing Monitor attachment"
    end
  end
end
