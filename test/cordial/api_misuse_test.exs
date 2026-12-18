defmodule Cordial.ApiMisuseTest do
  # Malformed arguments and options to the Layer 3 API are programming errors:
  # they raise before any I/O instead of returning `{:error, %Cordial.Error{}}`.
  use ExUnit.Case, async: true

  alias Cordial.{Device, Diagnostics, Lockdown, Monitor, Syslog}

  @unused_endpoint {:local, "/nonexistent/cordial-api-misuse.sock"}

  test "Cordial discovery functions raise on malformed options" do
    assert_raise FunctionClauseError, fn -> Cordial.devices(:bad) end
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
    assert_raise FunctionClauseError, fn -> Cordial.connect("UDID", 62_078, :bad) end
    assert_raise ArgumentError, ~r/invalid target/, fn -> Cordial.connect(12, 62_078) end

    assert_raise ArgumentError, ~r/invalid target/, fn ->
      Cordial.connect(%Device{id: nil, udid: "UDID"}, 62_078, endpoint: @unused_endpoint)
    end

    assert_raise FunctionClauseError, fn -> Cordial.with_session("UDID", :bad, & &1) end
    assert_raise FunctionClauseError, fn -> Cordial.with_session("UDID", [], :not_a_fun) end

    assert_raise ArgumentError, ~r/invalid :timeout/, fn ->
      Cordial.with_session("UDID", [timeout: :soon], & &1)
    end

    assert_raise ArgumentError, ~r/invalid target/, fn -> Cordial.with_session(1.5, & &1) end
    assert_raise FunctionClauseError, fn -> Cordial.open_service("UDID", :svc) end
  end

  test "Cordial.Lockdown raises on malformed options before connecting" do
    assert_raise FunctionClauseError, fn -> Lockdown.open("UDID", :bad) end
    assert_raise ArgumentError, ~r/keyword list/, fn -> Lockdown.open("UDID", [:bad]) end
    assert_raise FunctionClauseError, fn -> Lockdown.start_link(:bad) end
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
    assert_raise FunctionClauseError, fn -> Monitor.start_link(:bad) end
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
    assert_raise FunctionClauseError, fn -> Diagnostics.ioregistry("UDID", :bad) end
  end

  test "option errors do not include the options themselves" do
    err =
      assert_raise ArgumentError, fn ->
        Lockdown.open("UDID", [{:pair_record, %{"HostPrivateKey" => "secret"}}, :bad])
      end

    refute Exception.message(err) =~ "secret"
  end
end
