defmodule Cordial.ApiMisuseTest do
  # Malformed arguments and options to the Layer 3 API are programming errors:
  # they raise before any I/O instead of returning `{:error, %Cordial.Error{}}`.
  use ExUnit.Case, async: true

  alias Cordial.{Device, Diagnostics, Lockdown, Monitor, Syslog}

  @unused_endpoint {:local, "/nonexistent/cordial-api-misuse.sock"}

  test "Cordial discovery functions raise on malformed options" do
    assert_raise ArgumentError, fn -> Cordial.devices(:bad) end
    assert_raise ArgumentError, ~r/keyword list/, fn -> Cordial.devices([:bad]) end
    assert_raise ArgumentError, ~r/invalid :timeout/, fn -> Cordial.devices(timeout: -1) end

    assert_raise ArgumentError, ~r/invalid :transport/, fn ->
      Cordial.read_buid(transport: "x")
    end

    assert_raise ArgumentError, ~r/invalid :max_frame_size/, fn ->
      Cordial.devices(endpoint: @unused_endpoint, max_frame_size: 1)
    end

    assert_raise FunctionClauseError, fn -> Cordial.device(123) end
    assert_raise FunctionClauseError, fn -> Cordial.read_pair_record(:udid) end
    assert {:error, %Cordial.Error{reason: :pair_record_not_found}} = Cordial.read_pair_record("")
  end

  test "Cordial.connect/3, with_session/3 and open_service/3 raise on misuse" do
    assert_raise FunctionClauseError, fn -> Cordial.connect("UDID", 0) end
    assert_raise ArgumentError, fn -> Cordial.connect("UDID", 62_078, :bad) end
    assert_raise ArgumentError, ~r/invalid target/, fn -> Cordial.connect(12, 62_078) end

    assert_raise ArgumentError, ~r/invalid target/, fn ->
      Cordial.connect(%Device{id: nil, udid: "UDID"}, 62_078, endpoint: @unused_endpoint)
    end

    assert_raise ArgumentError, fn -> Cordial.with_session("UDID", :bad, & &1) end
    assert_raise FunctionClauseError, fn -> Cordial.with_session("UDID", [], :not_a_fun) end

    assert_raise ArgumentError, ~r/invalid :timeout/, fn ->
      Cordial.with_session("UDID", [timeout: :soon], & &1)
    end

    assert_raise ArgumentError, ~r/invalid target/, fn -> Cordial.with_session(1.5, & &1) end
    assert_raise FunctionClauseError, fn -> Cordial.open_service("UDID", :svc) end
  end

  test "with_connection rejects borrowed workers, invalid options and non-function callbacks" do
    assert_raise ArgumentError, fn -> Lockdown.with_connection(self(), &Lockdown.phase/1) end

    for opts <- [:bad, [owner: nil], [unknown: true]] do
      assert_raise ArgumentError, fn ->
        Lockdown.with_connection("UDID", opts, &Lockdown.phase/1)
      end
    end

    assert_raise FunctionClauseError, fn -> Lockdown.with_connection("UDID", [], :not_a_fun) end
  end

  test "Cordial.Lockdown raises on malformed options before connecting" do
    assert_raise ArgumentError, fn -> Lockdown.open("UDID", :bad) end
    assert_raise ArgumentError, ~r/keyword list/, fn -> Lockdown.open("UDID", [:bad]) end
    assert_raise ArgumentError, fn -> Lockdown.start_link(:bad) end
    assert_raise ArgumentError, ~r/invalid :device/, fn -> Lockdown.start_link([]) end

    assert_raise ArgumentError, ~r/invalid :name/, fn ->
      Lockdown.start_link(device: "UDID", endpoint: @unused_endpoint, name: "x")
    end

    for {key, value} <- [
          transport: "x",
          codec: nil,
          max_frame_size: -1,
          owner: :not_a_pid,
          timeout: -1,
          supervisor: 123,
          supervisor: {:not_a_server},
          supervisor: nil,
          supervisor: {:via, nil, :sup},
          name: 123,
          name: {:via, true, :name}
        ] do
      assert_raise ArgumentError, ~r/invalid #{inspect(key)}/, fn ->
        Lockdown.open("UDID", [{:endpoint, @unused_endpoint}, {key, value}])
      end
    end

    assert_raise ArgumentError, ~r/invalid :timeout/, fn ->
      Lockdown.query_type(self(), timeout: -1)
    end

    assert_raise FunctionClauseError, fn -> Lockdown.start_service(self(), "") end
    assert_raise ArgumentError, ~r/invalid :timeout/, fn -> Lockdown.stop(self(), -1) end
    assert_raise ArgumentError, ~r/invalid :timeout/, fn -> Lockdown.stop(self(), timeout: -1) end
  end

  test "Cordial.Monitor raises on malformed options" do
    assert_raise ArgumentError, fn -> Monitor.start_link(:bad) end
    assert_raise ArgumentError, ~r/keyword list/, fn -> Monitor.start_link([:bad]) end
    assert_raise ArgumentError, ~r/invalid :timeout/, fn -> Monitor.devices(self(), -1) end

    assert_raise ArgumentError, ~r/invalid :timeout/, fn ->
      Monitor.subscribe(self(), :t, timeout: -1)
    end

    assert_raise ArgumentError, ~r/invalid :timeout/, fn ->
      Monitor.unsubscribe(self(), :t, -1)
    end
  end

  test "Cordial.Syslog and Cordial.Diagnostics raise on malformed options" do
    assert_raise ArgumentError, ~r/invalid :timeout/, fn -> Syslog.stream("UDID", timeout: -1) end

    assert_raise ArgumentError, ~r/invalid :timeout/, fn ->
      Syslog.open("UDID", :t, timeout: -1)
    end

    assert_raise ArgumentError, ~r/keyword list/, fn -> Syslog.open("UDID", :t, [:bad]) end
    assert_raise ArgumentError, fn -> Diagnostics.ioregistry("UDID", :bad) end
  end

  defmodule RecordingTransport do
    def connect(observer, _timeout) do
      send(observer, :connect)
      {:error, :unexpected_connect}
    end
  end

  test "invalid options fail before opening a transport" do
    route = [transport: RecordingTransport, endpoint: self()]

    for call <- [
          fn -> Cordial.devices([timout: 1] ++ route) end,
          fn -> Cordial.read_pair_record("", [unexpected: true] ++ route) end,
          fn -> Cordial.connect("UDID", 1234, [timeout: :bad] ++ route) end,
          fn -> Cordial.with_session("UDID", [host_id: 1] ++ route, & &1) end,
          fn -> Cordial.open_service("UDID", "svc", [system_buid: ""] ++ route) end,
          fn -> Lockdown.open("UDID", [pair_record: :bad] ++ route) end,
          fn -> Lockdown.start_link([device: "UDID", supervisor: self()] ++ route) end,
          fn -> Lockdown.open("UDID", [codec: Map] ++ route) end,
          fn -> Monitor.start_link([stop_on_close?: 0] ++ route) end,
          fn -> Monitor.start_link([timeout: 10] ++ route) end,
          fn -> Diagnostics.restart("UDID", [plane: "IOPower"] ++ route) end,
          fn -> Diagnostics.mobilegestalt("UDID", ["Model"], [name: "entry"] ++ route) end,
          fn -> Syslog.stream("UDID", [active: true] ++ route) end,
          fn -> Syslog.open("UDID", :tag, [recv_timeout: 1] ++ route) end,
          fn -> Syslog.stream("UDID", route ++ [:bad]) end
        ] do
      assert_raise ArgumentError, call
    end

    refute_received :connect
    assert {:error, _} = Cordial.devices(route)
    assert_received :connect
  end

  test "supervisor failures and child specs do not print pair records" do
    secret = "synthetic-private-key"
    record = %{"HostPrivateKey" => secret}
    spec = Lockdown.child_spec(device: "UDID", pair_record: record)
    refute inspect(spec) =~ secret

    plain =
      start_supervised!(%{
        id: :plain,
        start: {Supervisor, :start_link, [[], [strategy: :one_for_one]]}
      })

    for supervisor <- [plain, self()] do
      error =
        assert_raise ArgumentError, ~r/:supervisor/, fn ->
          Lockdown.open("UDID", supervisor: supervisor, pair_record: record)
        end

      refute Exception.message(error) =~ secret
    end
  end

  test "linked Lockdown requires one valid target and accepts optional nil defaults" do
    for opts <- [[device: nil, udid: "UDID"], [device: "UDID", udid: nil]] do
      assert %{restart: :temporary} =
               Lockdown.child_spec(opts ++ [pair_record: nil, owner: nil, max_frame_size: nil])
    end

    for opts <- [[device: "a", udid: "b"], [device: <<255>>], [udid: <<255>>]] do
      assert_raise ArgumentError, fn -> Lockdown.child_spec(opts) end
    end
  end

  test "kee cannot widen a GetValue request, even before looking up the worker" do
    assert_raise ArgumentError, ~r/:kee/, fn ->
      Lockdown.get_value(self(), kee: "DeviceName")
    end
  end

  test "invalid options and setup overrides fail before contacting a borrowed worker" do
    for call <- [
          fn -> Lockdown.get_value(self(), key: 1) end,
          fn -> Lockdown.start_session(self(), host_id: nil) end,
          fn -> Lockdown.query_type(self(), timout: 50) end,
          fn -> Lockdown.pair(self(), pair_record: [123]) end,
          fn -> Monitor.devices(self(), other: 1) end,
          fn -> Monitor.stop(self(), -1) end,
          fn -> Cordial.with_session(self(), [pair_record: %{}], & &1) end,
          fn -> Cordial.open_service(self(), "svc", name: :worker) end,
          fn -> Diagnostics.sleep(self(), supervisor: self()) end,
          fn -> Syslog.stream(self(), host_id: "ignored") end
        ] do
      assert_raise ArgumentError, call
    end
  end

  test "validation messages never echo rejected values" do
    secret = "synthetic-private-key"

    for call <- [
          fn -> Lockdown.get_value(self(), kee: secret) end,
          fn -> Lockdown.get_value(self(), key: [secret]) end,
          fn -> Lockdown.open("UDID", pair_record: [password: secret]) end,
          fn -> Monitor.start_link(endpoint: {:tcp, secret, 0}) end,
          fn -> Syslog.open("UDID", :tag, active: secret) end
        ] do
      error = assert_raise ArgumentError, call
      refute Exception.message(error) =~ secret
    end
  end

  test "option errors do not include the options themselves" do
    err =
      assert_raise ArgumentError, fn ->
        Lockdown.open("UDID", [{:pair_record, %{"HostPrivateKey" => "secret"}}, :bad])
      end

    refute Exception.message(err) =~ "secret"
  end
end
