defmodule Cordial.NodeLocalTest do
  use ExUnit.Case, async: true

  alias Cordial.{Error, Lockdown}
  alias Cordial.Test.{DevicePeer, MockUsbmuxd}

  defmodule RemoteName do
    def whereis_name(pid), do: pid
  end

  test "attachments survive distribution startup but cannot travel with a session to another VM" do
    tls = MockUsbmuxd.tls_materials()
    service = %{port: 52_001, ssl?: false, handler: fn _, _ -> :ok end}

    {:ok, mock} =
      MockUsbmuxd.start_link(
        listen: :tcp,
        devices: [%{id: 7, udid: "phone"}],
        pair_records: %{"phone" => tls.pair_record_map},
        server_ssl_opts: tls.server_ssl_opts,
        lockdown: %{services: %{"test" => service}}
      )

    on_exit(fn -> MockUsbmuxd.stop(mock) end)
    {:tcp, _, port} = MockUsbmuxd.endpoint(mock)

    args =
      ~w(+S 2 -start_epmd false -erl_epmd_port 0 -kernel inet_dist_use_interface {127,0,0,1} -pa)c

    {:ok, peer, _} = :peer.start_link(%{connection: :standard_io, args: args ++ :code.get_path()})

    try do
      # The peer is still unnamed. Even a direct transfer over its control
      # channel must not alias a local attachment with the same numeric ID.
      {:ok, _} = :peer.call(peer, :application, :ensure_all_started, [:cordial])
      opts = [endpoint: MockUsbmuxd.endpoint(mock)]
      {:ok, [early]} = :peer.call(peer, Cordial, :devices, [opts])
      MockUsbmuxd.clear_events(mock)
      assert {:error, %Error{reason: :invalid_target}} = Cordial.connect(early, 8100)
      assert MockUsbmuxd.events(mock) == []

      {device, attachment, conn} = :peer.call(peer, DevicePeer, :open, [port], 15_000)
      assert node(conn) != node()
      events = MockUsbmuxd.events(mock)
      assert Enum.count(events, &(&1 == :list_devices)) == 1
      assert {:connect, 7, 52_001} in events
      MockUsbmuxd.clear_events(mock)

      for target <- [device, attachment] do
        assert {:error, %Error{reason: :invalid_target}} = Cordial.connect(target, 8100)
        assert {:error, %Error{reason: :invalid_target}} = Lockdown.open(target)
        assert {:error, %Error{reason: :invalid_target}} = Cordial.open_service(target, "test")
      end

      for server <- [conn, {:lockdown, node(conn)}, {:via, RemoteName, conn}] do
        assert {:error, %Error{reason: :invalid_target}} = Cordial.open_service(server, "test")

        assert {:error, %Error{reason: :invalid_target}} =
                 Cordial.with_session(server, fn _ -> flunk() end)

        assert {:error, %Error{reason: :invalid_target}} = Lockdown.start_service(server, "test")
        assert {:error, %Error{reason: :invalid_target}} = Lockdown.stop(server)
      end

      assert {:ok, :session_active} = :peer.call(peer, Lockdown, :phase, [conn])
      assert MockUsbmuxd.events(mock) == []
    after
      :peer.stop(peer)
    end
  end
end
