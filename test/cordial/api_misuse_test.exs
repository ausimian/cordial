defmodule Cordial.ApiMisuseTest do
  # Malformed arguments and options to the Layer 3 API are programming errors:
  # they raise before any I/O instead of returning `{:error, %Cordial.Error{}}`.
  use ExUnit.Case, async: true

  alias Cordial.{AFC, Channel, Device, Diagnostics, Lockdown, Monitor, Syslog}
  alias Cordial.Test.FakeTransport
  alias Cordial.Wire.{LengthFrame, MuxFrame}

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

  test "with_connection rejects PIDs, invalid options and non-function callbacks" do
    assert_raise ArgumentError, ~r/invalid target/, fn ->
      Lockdown.with_connection(self(), &Lockdown.query_type/1)
    end

    for opts <- [:bad, [owner: nil], [unknown: true], [supervisor: self()], [pair_record: %{}]] do
      assert_raise ArgumentError, fn ->
        Lockdown.with_connection("UDID", opts, &Lockdown.query_type/1)
      end
    end

    assert_raise FunctionClauseError, fn -> Lockdown.with_connection("UDID", [], :not_a_fun) end
  end

  test "Cordial.Lockdown raises on malformed options before connecting" do
    assert_raise ArgumentError, fn -> Lockdown.connect("UDID", :bad) end
    assert_raise ArgumentError, ~r/keyword list/, fn -> Lockdown.connect("UDID", [:bad]) end

    for target <- [12, self(), :name, %Device{id: nil, udid: "UDID"}] do
      assert_raise ArgumentError, ~r/invalid target/, fn ->
        Lockdown.connect(target, endpoint: @unused_endpoint)
      end
    end

    for {key, value} <- [transport: "x", max_frame_size: -1, timeout: -1] do
      assert_raise ArgumentError, ~r/invalid #{inspect(key)}/, fn ->
        Lockdown.connect("UDID", [{:endpoint, @unused_endpoint}, {key, value}])
      end
    end

    # A connection is a value: it has no owner, supervisor, name or credentials.
    for option <- [:owner, :supervisor, :name, :codec, :pair_record, :device, :udid] do
      assert_raise ArgumentError, ~r/#{inspect(option)}/, fn ->
        Lockdown.connect("UDID", [{:endpoint, @unused_endpoint}, {option, nil}])
      end
    end

    assert_raise ArgumentError, ~r/invalid :timeout/, fn ->
      Lockdown.query_type(self(), timeout: -1)
    end

    assert_raise FunctionClauseError, fn -> Lockdown.start_service(self(), "") end

    assert_raise ArgumentError, ~r/invalid :timeout/, fn ->
      Lockdown.stop_session(self(), timeout: -1)
    end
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

    assert_raise ArgumentError,
                 ~r/invalid :reconnect option \(:max_delay must be >= :initial_delay\)/,
                 fn ->
                   Monitor.child_spec(reconnect: [initial_delay: 500, max_delay: 100])
                 end

    assert %{id: Cordial.Monitor} = Monitor.Supervisor.child_spec(endpoint: @unused_endpoint)
  end

  test "Cordial.Syslog and Cordial.Diagnostics raise on malformed options" do
    assert_raise ArgumentError, ~r/invalid :timeout/, fn -> Syslog.stream("UDID", timeout: -1) end

    assert_raise ArgumentError, ~r/invalid :supervisor/, fn ->
      Syslog.stream("UDID", supervisor: Cordial.Syslog.Supervisor)
    end

    assert_raise ArgumentError, ~r/invalid :timeout/, fn ->
      Syslog.with_stream("UDID", [timeout: -1], & &1)
    end

    assert_raise ArgumentError, ~r/invalid :supervisor/, fn ->
      Syslog.with_stream("UDID", [supervisor: Cordial.Syslog.Supervisor], & &1)
    end

    assert_raise ArgumentError, ~r/keyword list/, fn ->
      Syslog.with_stream("UDID", :bad, & &1)
    end

    assert_raise FunctionClauseError, fn -> Syslog.with_stream("UDID", :not_a_fun) end
    assert_raise FunctionClauseError, fn -> Syslog.with_stream("UDID", fn -> :ok end) end
    assert_raise FunctionClauseError, fn -> Syslog.with_stream("UDID", [], :not_a_fun) end

    assert_raise FunctionClauseError, fn ->
      Syslog.with_stream("UDID", [], fn a, b -> {a, b} end)
    end

    assert_raise ArgumentError, ~r/invalid :timeout/, fn ->
      Syslog.open("UDID", :t, timeout: -1)
    end

    assert_raise ArgumentError, ~r/invalid :supervisor/, fn ->
      Syslog.open("UDID", :t, supervisor: Cordial.Syslog.Supervisor)
    end

    assert_raise ArgumentError, ~r/keyword list/, fn -> Syslog.open("UDID", :t, [:bad]) end
    assert_raise ArgumentError, fn -> Diagnostics.ioregistry("UDID", :bad) end
  end

  test "Cordial.AFC raises on invalid options, paths, channels, and callbacks before I/O" do
    route = [transport: RecordingTransport, endpoint: self()]
    dummy_ch = Channel.new(RecordingTransport, :fake_sock, false)
    afc = AFC.from_channel(dummy_ch)

    assert_raise ArgumentError, ~r/expected a %Cordial.Channel\{\}/, fn ->
      AFC.from_channel(:not_a_channel)
    end

    assert_raise ArgumentError, ~r/invalid :max_frame_size/, fn ->
      AFC.from_channel(dummy_ch, max_frame_size: 39)
    end

    assert_raise ArgumentError, ~r/invalid :unknown/, fn ->
      AFC.from_channel(dummy_ch, unknown: true)
    end

    # with_client rejects %Channel{} and non-function callbacks before I/O
    assert_raise ArgumentError, ~r/invalid target/, fn ->
      AFC.with_client(dummy_ch, & &1)
    end

    assert_raise ArgumentError, ~r/invalid target/, fn ->
      AFC.open(dummy_ch)
    end

    assert_raise FunctionClauseError, fn -> AFC.with_client("UDID", :not_a_fun) end
    assert_raise FunctionClauseError, fn -> AFC.with_client("UDID", [], :not_a_fun) end
    assert_raise FunctionClauseError, fn -> AFC.with_file(afc, "/", :not_a_fun) end
    assert_raise FunctionClauseError, fn -> AFC.with_file(afc, "/", [], :not_a_fun) end

    for call <- [
          fn -> AFC.open("UDID", [service: ""] ++ route) end,
          fn -> AFC.open("UDID", [service: 123] ++ route) end,
          fn -> AFC.open("UDID", [max_frame_size: 10] ++ route) end,
          fn -> AFC.open("UDID", [host_id: "h"] ++ route) end,
          fn -> AFC.with_client("UDID", [service: ""] ++ route, & &1) end,
          fn -> AFC.with_client("UDID", [unknown: 1] ++ route, & &1) end,
          fn -> AFC.list_dir(afc, "") end,
          fn -> AFC.list_dir(afc, "/bad\0path") end,
          fn -> AFC.list_dir(afc, <<0xFF, 0xFE>>) end,
          fn -> AFC.stat(afc, :not_a_path) end,
          fn -> AFC.stat(afc, "/a\0b") end,
          fn -> AFC.with_file(afc, "", & &1) end,
          fn -> AFC.with_file(afc, "/a\0b", & &1) end,
          fn -> AFC.read_file(afc, "") end,
          fn -> AFC.read_file(afc, "/a\0b") end,
          fn -> AFC.read_file(afc, "/ok", max_bytes: -1) end,
          fn -> AFC.read_file(afc, "/ok", chunk_size: 0) end,
          fn -> AFC.read_file(afc, "/ok", unknown: true) end,
          fn -> AFC.read_chunk(:not_a_file, 16) end,
          fn -> AFC.close(:not_an_afc) end,
          fn -> AFC.close(afc, -1) end
        ] do
      assert_raise ArgumentError, call
    end

    refute_received :connect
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
          fn -> Cordial.with_session("UDID", [pair_record: :bad] ++ route, & &1) end,
          fn -> Cordial.with_session("UDID", [supervisor: self()] ++ route, & &1) end,
          fn -> Cordial.open_service("UDID", "svc", [supervisor: self()] ++ route) end,
          fn -> Lockdown.connect("UDID", [pair_record: %{}] ++ route) end,
          fn -> Lockdown.connect("UDID", [codec: Map] ++ route) end,
          fn -> Diagnostics.restart("UDID", [supervisor: self()] ++ route) end,
          fn -> Monitor.start_link([stop_on_close?: 0] ++ route) end,
          fn -> Monitor.start_link([trap_exit?: 0] ++ route) end,
          fn -> Monitor.child_spec([trap_exit?: 0] ++ route) end,
          fn -> Monitor.start_link([timeout: -1] ++ route) end,
          fn -> Monitor.start_link([timeout: :soon] ++ route) end,
          fn -> Monitor.child_spec([timeout: -1] ++ route) end,
          fn -> Monitor.start_link([await_listen?: false] ++ route) end,
          fn -> Monitor.child_spec([await_listen?: false] ++ route) end,
          fn -> Monitor.start_link([reconnect: true] ++ route) end,
          fn -> Monitor.start_link([reconnect: []] ++ route) end,
          fn -> Monitor.start_link([reconnect: :bad] ++ route) end,
          fn -> Monitor.child_spec([reconnect: :bad] ++ route) end,
          fn -> Monitor.child_spec([reconnect: [:bad]] ++ route) end,
          fn -> Monitor.child_spec([reconnect: [unknown: 1]] ++ route) end,
          fn -> Monitor.child_spec([reconnect: [initial_delay: 0]] ++ route) end,
          fn -> Monitor.child_spec([reconnect: [initial_delay: 0x1_0000_0000]] ++ route) end,
          fn -> Monitor.child_spec([reconnect: [max_delay: 100]] ++ route) end,
          fn -> Monitor.child_spec([reconnect: [max_delay: 0x1_0000_0000]] ++ route) end,
          fn ->
            Monitor.child_spec([reconnect: [initial_delay: 500, max_delay: 100]] ++ route)
          end,
          fn -> Monitor.child_spec([reconnect: [jitter: -0.1]] ++ route) end,
          fn -> Monitor.child_spec([reconnect: [jitter: 1.1]] ++ route) end,
          fn -> Monitor.child_spec([reconnect: [jitter: :none]] ++ route) end,
          fn -> Monitor.child_spec([reconnect: [max_attempts: 0]] ++ route) end,
          fn -> Monitor.child_spec([reconnect: [max_attempts: false]] ++ route) end,
          fn -> Monitor.child_spec([reconnect: [retry_initial?: :yes]] ++ route) end,
          fn -> Monitor.child_spec([timer: nil] ++ route) end,
          fn -> Monitor.child_spec([random: fn -> 0 end] ++ route) end,
          fn -> Monitor.Supervisor.child_spec([reconnect: false] ++ route) end,
          fn -> Monitor.Supervisor.child_spec([name: nil] ++ route) end,
          fn -> Monitor.Supervisor.start_link([reconnect: false] ++ route) end,
          fn -> Monitor.Supervisor.start_link([name: nil] ++ route) end,
          fn -> Monitor.Supervisor.start_link([timer: nil] ++ route) end,
          fn -> Monitor.Supervisor.start_link([random: fn -> 0 end] ++ route) end,
          fn -> Monitor.start_link([unknown: true] ++ route) end,
          fn -> Diagnostics.restart("UDID", [plane: "IOPower"] ++ route) end,
          fn -> Diagnostics.mobilegestalt("UDID", ["Model"], [name: "entry"] ++ route) end,
          fn -> Syslog.stream("UDID", [active: true] ++ route) end,
          fn -> Syslog.stream("UDID", [supervisor: Cordial.Syslog.Supervisor] ++ route) end,
          fn -> Syslog.with_stream("UDID", [active: true] ++ route, & &1) end,
          fn ->
            Syslog.with_stream("UDID", [supervisor: Cordial.Syslog.Supervisor] ++ route, & &1)
          end,
          fn -> Syslog.open("UDID", :tag, [recv_timeout: 1] ++ route) end,
          fn -> Syslog.open("UDID", :tag, [supervisor: Cordial.Syslog.Supervisor] ++ route) end,
          fn -> Syslog.stream("UDID", route ++ [:bad]) end
        ] do
      assert_raise ArgumentError, call
    end

    refute_received :connect
    assert {:error, _} = Cordial.devices(route)
    assert_received :connect
  end

  test "kee cannot widen a GetValue request, even before checking the target" do
    assert_raise ArgumentError, ~r/:kee/, fn ->
      Lockdown.get_value(self(), kee: "DeviceName")
    end
  end

  test "invalid options raise before checking the target" do
    for {expected, call} <- [
          {~r/invalid :key option/, fn -> Lockdown.get_value(self(), key: 1) end},
          {~r/invalid :host_id option/, fn -> Lockdown.start_session(self(), host_id: nil) end},
          {~r/invalid :timout option/, fn -> Lockdown.query_type(self(), timout: 50) end},
          {~r/invalid :pair_record option/, fn -> Lockdown.pair(self(), pair_record: [123]) end},
          {~r/invalid :other option/, fn -> Monitor.devices(self(), other: 1) end},
          {~r/invalid :timeout option/, fn -> Monitor.stop(self(), -1) end},
          {~r/invalid :supervisor option/,
           fn -> Diagnostics.sleep(self(), supervisor: Cordial.Syslog.Supervisor) end},
          {~r/invalid :host_id option/, fn -> Syslog.stream(self(), host_id: "ignored") end}
        ] do
      assert_raise ArgumentError, expected, call
    end
  end

  test "with_session/3 and open_service/3 check the target before options" do
    assert_raise ArgumentError, ~r/invalid target/, fn ->
      Cordial.with_session(self(), [pair_record: %{}], & &1)
    end

    assert_raise ArgumentError, ~r/invalid target/, fn ->
      Cordial.open_service(self(), "svc", name: :worker)
    end
  end

  defmodule UnexpectedTransport do
    def connect(_endpoint, _timeout), do: raise("unexpected connect")
  end

  defp live_session do
    endpoint = start_supervised!({FakeTransport, notify: self()}, id: make_ref())
    test = self()

    spawn_link(fn ->
      :ok = FakeTransport.attach_peer(endpoint)
      {:ok, frame} = FakeTransport.peer_recv(endpoint, 5_000)
      {:ok, %{tag: tag}} = MuxFrame.decode_plist(frame)
      {:ok, connected} = MuxFrame.encode_plist(tag, %{"MessageType" => "Result", "Number" => 0})
      :ok = FakeTransport.peer_send(endpoint, connected)
      serve_session(endpoint, test)
    end)

    opts = [transport: FakeTransport, endpoint: endpoint]
    {:ok, conn} = Lockdown.connect(%Device{id: 8, udid: "UDID-BORROWED"}, opts)
    assert_received {:fake_transport_connected, id}
    assert_received {:fake_transport_sent, ^id, _connect}

    {:ok, session} =
      Lockdown.start_session(conn, pair_record: %{"HostID" => "host", "SystemBUID" => "buid"})

    assert_received {:device_request, %{"Request" => "StartSession"}}
    assert_received {:fake_transport_sent, ^id, _start_session}
    on_exit(fn -> Lockdown.close(session) end)

    %{session: session, endpoint: endpoint, id: id}
  end

  defp serve_session(endpoint, test) do
    case FakeTransport.peer_recv(endpoint, :infinity) do
      {:ok, <<size::unsigned-big-32, body::binary-size(size)>>} ->
        {:ok, request} = LengthFrame.decode_raw_plist(body)
        send(test, {:device_request, request})

        reply =
          case request do
            %{"Request" => "StartSession"} ->
              %{"SessionID" => "sid", "EnableSessionSSL" => false}

            %{"Request" => "QueryType"} ->
              %{"Type" => "com.apple.mobile.lockdown"}

            _other ->
              %{"Error" => "UnexpectedRequest"}
          end

        {:ok, frame} = LengthFrame.encode_plist(reply)
        :ok = FakeTransport.peer_send(endpoint, frame)
        serve_session(endpoint, test)

      {:error, _reason} ->
        :ok
    end
  end

  test "borrowed session entry points reject disallowed and conflicting options before use" do
    %{session: session, endpoint: endpoint, id: id} = live_session()
    other_endpoint = start_supervised!({FakeTransport, notify: self()}, id: make_ref())

    # Post-#139 :supervisor is an unknown option, so even a caller-registered
    # name is rejected before touching the session or triggering a self-call.
    caller_name = :"cordial_api_misuse_self_#{System.unique_integer([:positive])}"
    true = Process.register(self(), caller_name)

    try do
      run_borrowed_session_checks(session, endpoint, other_endpoint, id, caller_name)
    after
      Process.unregister(caller_name)
    end
  end

  defp run_borrowed_session_checks(session, endpoint, other_endpoint, id, caller_name) do
    secret_key = "synthetic-borrowed-private-key"
    secret_cert = "synthetic-borrowed-host-cert"
    secret_record = %{"HostPrivateKey" => secret_key, "HostCertificate" => secret_cert}

    callback = fn _ -> send(self(), :callback_ran) end

    ioregistry_entry = fn opts -> Diagnostics.ioregistry(session, opts) end

    other_non_syslog_entries = [
      fn opts -> Cordial.open_service(session, "svc", opts) end,
      fn opts -> Cordial.with_service(session, "svc", opts, callback) end,
      fn opts -> Diagnostics.restart(session, opts) end,
      fn opts -> Diagnostics.shutdown(session, opts) end,
      fn opts -> Diagnostics.sleep(session, opts) end,
      fn opts -> Diagnostics.mobilegestalt(session, ["ProductType"], opts) end
    ]

    non_syslog_entries = other_non_syslog_entries ++ [ioregistry_entry]

    syslog_open_entry = fn opts -> Syslog.open(session, :tag, opts) end
    syslog_stream_entry = fn opts -> Syslog.stream(session, opts) end
    syslog_with_stream_entry = fn opts -> Syslog.with_stream(session, opts, callback) end
    afc_open_entry = fn opts -> AFC.open(session, opts) end
    afc_with_client_entry = fn opts -> AFC.with_client(session, opts, callback) end

    common_entries =
      non_syslog_entries ++
        [
          syslog_open_entry,
          syslog_stream_entry,
          syslog_with_stream_entry,
          afc_open_entry,
          afc_with_client_entry
        ]

    common_cases = [
      {~r/invalid :supervisor option/,
       [supervisor: Cordial.Syslog.Supervisor, pair_record: secret_record]},
      {~r/invalid :supervisor option/, [supervisor: caller_name, pair_record: secret_record]},
      {~r/invalid :host_id option/, [host_id: secret_key, pair_record: secret_record]},
      {~r/invalid :system_buid option/, [system_buid: secret_key, pair_record: secret_record]},
      {~r/invalid :pair_record option/, [pair_record: [password: secret_key]]},
      {~r/invalid :pair_record option/, [pair_record: secret_key]},
      {~r/invalid :pair_record option/, [pair_record: %Device{id: 1, udid: secret_key}]},
      {~r/invalid :endpoint option/, [endpoint: other_endpoint, pair_record: secret_record]},
      {~r/invalid :endpoint option/,
       [endpoint: other_endpoint, endpoint: endpoint, pair_record: secret_record]},
      {~r/invalid :transport option/,
       [transport: UnexpectedTransport, pair_record: secret_record]}
    ]

    for entry <- common_entries, {expected, opts} <- common_cases do
      error = assert_raise ArgumentError, expected, fn -> entry.(opts) end
      refute Exception.message(error) =~ secret_key
      refute Exception.message(error) =~ secret_cert
    end

    extra_cases = [
      {~r/invalid :max_frame_size option/, [max_frame_size: 1024, pair_record: secret_record],
       non_syslog_entries},
      {~r/invalid :name option/, [name: :worker, pair_record: secret_record],
       other_non_syslog_entries ++
         [syslog_stream_entry, syslog_with_stream_entry, afc_open_entry, afc_with_client_entry]},
      {~r/invalid :recv_timeout option/, [recv_timeout: 500, pair_record: secret_record],
       non_syslog_entries ++ [syslog_open_entry, afc_open_entry, afc_with_client_entry]},
      {~r/invalid :active option/, [active: true, pair_record: secret_record],
       non_syslog_entries ++
         [syslog_stream_entry, syslog_with_stream_entry, afc_open_entry, afc_with_client_entry]}
    ]

    for {expected, opts, entries} <- extra_cases, entry <- entries do
      error = assert_raise ArgumentError, expected, fn -> entry.(opts) end
      refute Exception.message(error) =~ secret_key
      refute Exception.message(error) =~ secret_cert
    end

    # with_session/3 rejects a Session target before validating options,
    # without disclosing credentials or touching the session.
    error =
      assert_raise ArgumentError, ~r/invalid target/, fn ->
        Cordial.with_session(session, [pair_record: secret_record], callback)
      end

    refute Exception.message(error) =~ secret_key
    refute Exception.message(error) =~ secret_cert

    refute_received :callback_ran
    refute_received {:fake_transport_connected, _}
    refute_received {:fake_transport_sent, ^id, _}
    refute_received {:device_request, _}
    refute_received {:fake_transport_closed, ^id}

    assert {:ok, "com.apple.mobile.lockdown"} = Lockdown.query_type(session)
    assert_received {:device_request, %{"Request" => "QueryType"}}
  end

  test "validation messages never echo rejected values" do
    secret = "synthetic-private-key"

    for call <- [
          fn -> Lockdown.get_value(self(), kee: secret) end,
          fn -> Lockdown.get_value(self(), key: [secret]) end,
          fn -> Cordial.with_session("UDID", [pair_record: [password: secret]], & &1) end,
          fn -> Monitor.start_link(endpoint: {:tcp, secret, 0}) end,
          fn -> Monitor.child_spec(reconnect: [initial_delay: secret]) end,
          fn -> Monitor.child_spec(reconnect: [initial_delay: 500, max_delay: 100]) end,
          fn -> Monitor.child_spec(reconnect: secret) end,
          fn -> Syslog.open("UDID", :tag, active: secret) end
        ] do
      error = assert_raise ArgumentError, call
      refute Exception.message(error) =~ secret
    end
  end

  test "option errors do not include the options themselves" do
    err =
      assert_raise ArgumentError, fn ->
        Cordial.with_session(
          "UDID",
          [{:pair_record, %{"HostPrivateKey" => "secret"}}, :bad],
          & &1
        )
      end

    refute Exception.message(err) =~ "secret"
  end
end
