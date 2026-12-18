defmodule Cordial.SyslogTest do
  use ExUnit.Case, async: true

  import ExUnit.CaptureLog

  alias Cordial.{Device, Error, Lockdown, Syslog}
  alias Cordial.Test.{MockUsbmuxd, Sync}
  alias Cordial.Transport.Socket

  defmodule StallArmTransport do
    @behaviour Cordial.Transport

    @impl true
    def connect({endpoint, ctrl}, timeout) do
      mode = Agent.get(ctrl, & &1)

      case Socket.connect(endpoint, timeout) do
        {:ok, sock} -> {:ok, {sock, mode}}
        {:error, reason} -> {:error, reason}
      end
    end

    @impl true
    def send({sock, _mode}, payload, timeout), do: Socket.send(sock, payload, timeout)

    @impl true
    def recv({sock, {:delay_payload, delay_ms}}, len, timeout) when len > 16 do
      result = Socket.recv(sock, len, timeout)
      if match?({:ok, _}, result), do: Process.sleep(delay_ms)
      result
    end

    def recv({sock, _mode}, len, timeout), do: Socket.recv(sock, len, timeout)

    @impl true
    def setopts({_sock, {:stall, notify_pid}}, _opts) do
      Kernel.send(notify_pid, {:stalled_worker, self()})
      Process.sleep(:infinity)
    end

    def setopts({sock, _mode}, opts), do: Socket.setopts(sock, opts)

    @impl true
    def controlling_process({sock, {:pause_after_transfer, notify_pid}}, pid) do
      case Socket.controlling_process(sock, pid) do
        :ok ->
          Kernel.send(notify_pid, {:ownership_transferred, pid, self()})
          Process.sleep(:infinity)

        other ->
          other
      end
    end

    def controlling_process({sock, _mode}, pid), do: Socket.controlling_process(sock, pid)

    @impl true
    def upgrade_tls({sock, mode}, creds, timeout) do
      case Socket.upgrade_tls(sock, creds, timeout) do
        {:ok, upgraded} -> {:ok, {upgraded, mode}}
        {:error, reason} -> {:error, reason}
      end
    end

    @impl true
    def close({sock, _mode}), do: Socket.close(sock)

    @impl true
    def handle_msg(msg, {sock, _mode}), do: Socket.handle_msg(msg, sock)
  end

  defmodule RaisingVia do
    def whereis_name(_name), do: raise("via lookup boom")
  end

  defmodule ArgumentErrorVia do
    def whereis_name(_name), do: raise(ArgumentError, "via resolver bug")
  end

  defmodule CloseCountTransport do
    @behaviour Cordial.Transport

    @impl true
    def connect({endpoint, counter}, timeout) do
      case Socket.connect(endpoint, timeout) do
        {:ok, sock} -> {:ok, {sock, counter}}
        {:error, reason} -> {:error, reason}
      end
    end

    @impl true
    def send({sock, _counter}, payload, timeout), do: Socket.send(sock, payload, timeout)

    @impl true
    def recv({sock, _counter}, len, timeout), do: Socket.recv(sock, len, timeout)

    @impl true
    def setopts({sock, _counter}, opts), do: Socket.setopts(sock, opts)

    @impl true
    def controlling_process({sock, _counter}, pid), do: Socket.controlling_process(sock, pid)

    @impl true
    def upgrade_tls({sock, counter}, creds, timeout) do
      case Socket.upgrade_tls(sock, creds, timeout) do
        {:ok, upgraded} -> {:ok, {upgraded, counter}}
        {:error, reason} -> {:error, reason}
      end
    end

    @impl true
    def close({sock, counter}) do
      :atomics.add(counter, 1, 1)
      Socket.close(sock)
    end

    @impl true
    def handle_msg(msg, {sock, _counter}), do: Socket.handle_msg(msg, sock)
  end

  setup_all do
    {:ok, tls: MockUsbmuxd.tls_materials()}
  end

  defp start_mock(opts) do
    {:ok, mock} = MockUsbmuxd.start_link(opts)
    on_exit(fn -> MockUsbmuxd.stop(mock) end)
    {mock, MockUsbmuxd.endpoint(mock)}
  end

  defp send_peer(:tcp, sock, data), do: :gen_tcp.send(sock, data)
  defp send_peer(:ssl, sock, data), do: :ssl.send(sock, data)

  defp recv_peer(:tcp, sock, timeout), do: :gen_tcp.recv(sock, 0, timeout)
  defp recv_peer(:ssl, sock, timeout), do: :ssl.recv(sock, 0, timeout)

  defp setopts_peer(:tcp, sock, opts), do: :inet.setopts(sock, opts)
  defp setopts_peer(:ssl, sock, opts), do: :ssl.setopts(sock, opts)

  # Interactive syslog service handler: notifies `test_pid` when ready and when
  # the client closes the socket; accepts `{:send, bin}` and `:close` commands.
  defp interactive_syslog_handler(test_pid) do
    fn mode, sock ->
      :ok = setopts_peer(mode, sock, active: true)
      send(test_pid, {:syslog_peer_ready, self(), mode})
      interactive_loop(mode, sock, test_pid)
    end
  end

  defp interactive_loop(mode, sock, test_pid) do
    receive do
      {:send, bin} ->
        :ok = send_peer(mode, sock, bin)
        interactive_loop(mode, sock, test_pid)

      :close ->
        :ok

      {:tcp_closed, ^sock} ->
        send(test_pid, {:syslog_peer_closed, mode})
        :ok

      {:ssl_closed, ^sock} ->
        send(test_pid, {:syslog_peer_closed, mode})
        :ok

      {:tcp_error, ^sock, reason} ->
        send(test_pid, {:syslog_peer_closed, {mode, reason}})
        :ok

      {:ssl_error, ^sock, reason} ->
        send(test_pid, {:syslog_peer_closed, {mode, reason}})
        :ok
    after
      5_000 ->
        :ok
    end
  end

  describe "stream/2 blocking pull" do
    test "streams NUL-delimited entries across partial and coalesced chunks through a worker",
         %{tls: tls} do
      dev_cfg = %{id: 10, udid: "UDID-SYSLOG-10", connection_type: "USB"}
      dev_struct = %Device{id: 10, udid: "UDID-SYSLOG-10", connection_type: :usb}
      test_pid = self()

      handler = fn mode, sock ->
        :ok = send_peer(mode, sock, <<"par">>)
        :ok = send_peer(mode, sock, <<"tial-1", 0, "second", 0, "th">>)
        :ok = send_peer(mode, sock, <<"ird", 0, "trailing-unterminated">>)
        send(test_pid, {:syslog_eof_sent, mode})
      end

      {mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SYSLOG-10" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{port: 53_001, ssl?: false, handler: handler}
            }
          }
        )

      custom_sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})

      assert {:ok, stream} =
               Syslog.stream(dev_struct, endpoint: ep, supervisor: custom_sup)

      # Ephemeral lockdown session is already cleaned up; only the stream's worker remains.
      assert [{_, worker, :worker, [Cordial.Server.Syslog]}] =
               DynamicSupervisor.which_children(custom_sup)

      assert worker == stream.worker
      assert Enum.to_list(stream) == ["partial-1", "second", "third"]
      assert_receive {:syslog_eof_sent, :tcp}, 5_000
      Sync.assert_no_children(custom_sup)
      refute :list_devices in MockUsbmuxd.events(mock)
    end

    test "supports TLS syslog_relay and reuses an already-open Lockdown session without closing it",
         %{tls: tls} do
      dev_cfg = %{id: 11, udid: "UDID-SYSLOG-11", connection_type: "USB"}

      handler = fn mode, sock ->
        :ok = send_peer(mode, sock, <<"tls-line-1", 0, "tls-line-2", 0>>)
      end

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SYSLOG-11" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{port: 53_002, ssl?: true, handler: handler}
            }
          }
        )

      {:ok, conn} = Lockdown.open("UDID-SYSLOG-11", endpoint: ep)
      on_exit(fn -> Lockdown.stop(conn) end)
      assert :ok == Lockdown.start_session(conn)

      assert {:ok, stream} = Syslog.stream(conn)
      assert Enum.to_list(stream) == ["tls-line-1", "tls-line-2"]

      # Reused Lockdown session stays open and usable after the stream finishes.
      assert {:ok, "Mock iPhone"} = Lockdown.get_value(conn, key: "DeviceName")
    end

    test "closes the channel automatically when the stream halts early (Enum.take/2)", %{
      tls: tls
    } do
      dev_cfg = %{id: 12, udid: "UDID-SYSLOG-12", connection_type: "USB"}
      test_pid = self()

      handler = fn mode, sock ->
        :ok = send_peer(mode, sock, <<"one", 0, "two", 0, "three", 0>>)

        case recv_peer(mode, sock, 5_000) do
          {:error, :closed} -> send(test_pid, {:peer_observed_close, mode})
          other -> send(test_pid, {:peer_unexpected, other})
        end
      end

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SYSLOG-12" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{port: 53_003, ssl?: false, handler: handler}
            }
          }
        )

      assert {:ok, stream} = Syslog.stream("UDID-SYSLOG-12", endpoint: ep)
      assert Enum.take(stream, 2) == ["one", "two"]
      assert_receive {:peer_observed_close, :tcp}, 5_000
    end

    test "closes the channel on framing error, recv_timeout, and consumer exception", %{tls: tls} do
      dev_cfg = %{id: 13, udid: "UDID-SYSLOG-13", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SYSLOG-13" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_004,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      # 1. Oversized frame raises %Cordial.Error{reason: :invalid_frame} and closes channel
      assert {:ok, stream1} = Syslog.stream("UDID-SYSLOG-13", endpoint: ep, max_frame_size: 4)
      assert_receive {:syslog_peer_ready, peer1, :tcp}, 5_000
      send(peer1, {:send, <<"12345", 0>>})

      err =
        assert_raise Error, fn ->
          Enum.to_list(stream1)
        end

      assert %Error{reason: :invalid_frame, detail: :frame_too_large} = err
      assert_receive {:syslog_peer_closed, :tcp}, 5_000

      # 2. recv_timeout raises %Cordial.Error{reason: :timeout} and closes channel
      assert {:ok, stream2} = Syslog.stream("UDID-SYSLOG-13", endpoint: ep, recv_timeout: 50)
      assert_receive {:syslog_peer_ready, _peer2, :tcp}, 5_000

      timeout_err =
        assert_raise Error, fn ->
          Enum.to_list(stream2)
        end

      assert %Error{reason: :timeout} = timeout_err
      assert_receive {:syslog_peer_closed, :tcp}, 5_000

      # 3. Consumer callback exception still closes channel via Stream.resource after_fun
      assert {:ok, stream3} = Syslog.stream("UDID-SYSLOG-13", endpoint: ep)
      assert_receive {:syslog_peer_ready, peer3, :tcp}, 5_000
      send(peer3, {:send, <<"boom-line", 0>>})

      assert_raise RuntimeError, "consumer boom", fn ->
        Enum.each(stream3, fn "boom-line" -> raise "consumer boom" end)
      end

      assert_receive {:syslog_peer_closed, :tcp}, 5_000

      # 4. Valid prefix entries followed by an oversized entry yield prefix entries before raising
      assert {:ok, stream4} = Syslog.stream("UDID-SYSLOG-13", endpoint: ep, max_frame_size: 4)
      assert_receive {:syslog_peer_ready, peer4, :tcp}, 5_000
      send(peer4, {:send, <<"ok1", 0, "ok2", 0, "12345", 0>>})

      err4 =
        assert_raise Error, fn ->
          Enum.each(stream4, fn entry -> send(test_pid, {:stream4_entry, entry}) end)
        end

      assert %Error{reason: :invalid_frame, detail: :frame_too_large} = err4
      assert_received {:stream4_entry, "ok1"}
      assert_received {:stream4_entry, "ok2"}
      assert_receive {:syslog_peer_closed, :tcp}, 5_000

      # 5. Early halt (Enum.take/2) on prefix entries closes cleanly without raising trailing error
      assert {:ok, stream5} = Syslog.stream("UDID-SYSLOG-13", endpoint: ep, max_frame_size: 4)
      assert_receive {:syslog_peer_ready, peer5, :tcp}, 5_000
      send(peer5, {:send, <<"ok1", 0, "ok2", 0, "12345", 0>>})

      assert Enum.take(stream5, 2) == ["ok1", "ok2"]
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
    end

    test "raises on invalid options and returns structured errors for a missing service",
         %{tls: tls} do
      dev_cfg = %{id: 14, udid: "UDID-SYSLOG-14", connection_type: "USB"}

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SYSLOG-14" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts
        )

      assert_raise FunctionClauseError, fn -> Syslog.stream("UDID-SYSLOG-14", :bad) end

      assert_raise ArgumentError, ~r/invalid :max_frame_size/, fn ->
        Syslog.stream("UDID-SYSLOG-14", endpoint: ep, max_frame_size: -1)
      end

      assert_raise ArgumentError, ~r/invalid :recv_timeout/, fn ->
        Syslog.stream("UDID-SYSLOG-14", endpoint: ep, recv_timeout: -1)
      end

      assert {:error, %Error{reason: :lockdown_error, detail: "InvalidService"}} =
               Syslog.stream("UDID-SYSLOG-14", endpoint: ep)
    end

    test "explicit close/1 releases unused streams (including after Enum.take(stream, 0)) idempotently",
         %{tls: tls} do
      dev_cfg = %{id: 15, udid: "UDID-SYSLOG-15", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SYSLOG-15" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_005,
                ssl?: true,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      {:ok, conn} = Lockdown.open("UDID-SYSLOG-15", endpoint: ep)
      on_exit(fn -> Lockdown.stop(conn) end)
      assert :ok == Lockdown.start_session(conn)

      # 1. Enum.take(stream, 0) returns [] without invoking Enumerable.reduce/3;
      #    calling Syslog.close/1 releases the channel and is idempotent.
      assert {:ok, %Syslog.Stream{} = stream1} = Syslog.stream(conn)
      assert_receive {:syslog_peer_ready, _peer1, :ssl}, 5_000

      result =
        try do
          Enum.take(stream1, 0)
        after
          assert :ok == Syslog.close(stream1)
        end

      assert result == []
      assert_receive {:syslog_peer_closed, :ssl}, 5_000
      assert :ok == Syslog.close(stream1)
      assert Enum.to_list(stream1) == []

      # 2. Never-enumerated stream closed directly via Syslog.close/1.
      assert {:ok, %Syslog.Stream{} = stream2} = Syslog.stream(conn)
      assert_receive {:syslog_peer_ready, _peer2, :ssl}, 5_000
      assert :ok == Syslog.close(stream2)
      assert_receive {:syslog_peer_closed, :ssl}, 5_000
      assert :ok == Syslog.close(stream2)
    end

    test "closes the channel at most once across immediate halt, suspend-then-halt, and normal streaming",
         %{tls: tls} do
      dev_cfg = %{id: 16, udid: "UDID-SYSLOG-16", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SYSLOG-16" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_006,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      close_counter = :atomics.new(1, signed: false)

      {:ok, conn} =
        Lockdown.open("UDID-SYSLOG-16",
          endpoint: {ep, close_counter},
          transport: CloseCountTransport
        )

      on_exit(fn -> Lockdown.stop(conn) end)
      assert :ok == Lockdown.start_session(conn)

      # 1. Immediate {:halt, acc} reduction (Enum.zip([], stream)) closes channel once.
      :atomics.put(close_counter, 1, 0)
      assert {:ok, stream1} = Syslog.stream(conn)
      assert_receive {:syslog_peer_ready, _peer1, :tcp}, 5_000
      assert Enum.zip([], stream1) == []
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      assert :atomics.get(close_counter, 1) == 1
      assert :ok == Syslog.close(stream1)
      assert :atomics.get(close_counter, 1) == 1

      # 2. Suspend then halt via Enumerable.reduce/3 closes channel once.
      :atomics.put(close_counter, 1, 0)
      assert {:ok, stream2} = Syslog.stream(conn)
      assert_receive {:syslog_peer_ready, _peer2, :tcp}, 5_000

      assert {:suspended, [], cont} =
               Enumerable.reduce(stream2, {:suspend, []}, fn entry, acc ->
                 {:cont, [entry | acc]}
               end)

      assert {:halted, []} = cont.({:halt, []})
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      assert :atomics.get(close_counter, 1) == 1

      # 3. Normal Stream.take/2 + explicit after close/1 closes channel once.
      :atomics.put(close_counter, 1, 0)
      assert {:ok, stream3} = Syslog.stream(conn)
      assert_receive {:syslog_peer_ready, peer3, :tcp}, 5_000
      send(peer3, {:send, <<"first", 0, "second", 0, "third", 0>>})

      entries =
        try do
          stream3 |> Stream.take(2) |> Enum.to_list()
        after
          assert :ok == Syslog.close(stream3)
        end

      assert entries == ["first", "second"]
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      assert :atomics.get(close_counter, 1) == 1

      # 4. Idempotent close/1 on unused stream + subsequent enumeration closes channel once.
      :atomics.put(close_counter, 1, 0)
      assert {:ok, stream4} = Syslog.stream(conn)
      assert_receive {:syslog_peer_ready, _peer4, :tcp}, 5_000
      assert :ok == Syslog.close(stream4)
      assert :ok == Syslog.close(stream4)
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      assert Enum.to_list(stream4) == []
      assert :atomics.get(close_counter, 1) == 1
    end

    test "renews credit across batches and only lets the caller enumerate", %{tls: tls} do
      dev_cfg = %{id: 17, udid: "UDID-SYSLOG-17", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SYSLOG-17" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_007,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      # 1. More entries than one credit batch arrive in order and the stream
      #    keeps pulling until EOF.
      assert {:ok, stream1} = Syslog.stream("UDID-SYSLOG-17", endpoint: ep)
      assert_receive {:syslog_peer_ready, peer1, :tcp}, 5_000
      entries = for i <- 1..100, do: "entry-#{i}"
      send(peer1, {:send, Enum.map_join(entries, &(&1 <> <<0>>))})
      send(peer1, :close)

      assert Enum.to_list(stream1) == entries
      refute Process.alive?(stream1.worker)
      refute_received {_tag, _event}

      # 2. Another process cannot enumerate the stream; the caller still can.
      assert {:ok, stream2} = Syslog.stream("UDID-SYSLOG-17", endpoint: ep)
      assert_receive {:syslog_peer_ready, peer2, :tcp}, 5_000

      raised =
        fn ->
          try do
            Enum.to_list(stream2)
          rescue
            e -> e
          end
        end
        |> Task.async()
        |> Task.await()

      assert %ArgumentError{message: message} = raised
      assert message =~ "only be enumerated by the process"

      send(peer2, {:send, <<"mine", 0>>})
      assert Enum.take(stream2, 1) == ["mine"]
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      refute Process.alive?(stream2.worker)
    end

    test "raises when the worker exits abnormally mid-enumeration", %{tls: tls} do
      dev_cfg = %{id: 18, udid: "UDID-SYSLOG-18", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SYSLOG-18" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_008,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      assert {:ok, stream} = Syslog.stream("UDID-SYSLOG-18", endpoint: ep)
      assert_receive {:syslog_peer_ready, _peer, :tcp}, 5_000
      # Start enumeration so the stream is monitoring the worker, then kill it.
      assert {:suspended, [], cont} =
               Enumerable.reduce(stream, {:suspend, []}, fn entry, acc ->
                 {:cont, [entry | acc]}
               end)

      Process.exit(stream.worker, :kill)

      err = assert_raise Error, fn -> cont.({:cont, []}) end
      assert %Error{reason: :transport_error, detail: :killed} = err
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      assert :ok == Syslog.close(stream)

      # A worker that fails through terminate/2 sends {tag, :closed} first; the
      # exit reason still makes the stream raise rather than end at EOF.
      assert {:ok, stream2} = Syslog.stream("UDID-SYSLOG-18", endpoint: ep)
      assert_receive {:syslog_peer_ready, _peer2, :tcp}, 5_000

      assert {:suspended, [], cont2} =
               Enumerable.reduce(stream2, {:suspend, []}, fn entry, acc ->
                 {:cont, [entry | acc]}
               end)

      capture_log(fn -> :ok = GenServer.stop(stream2.worker, :boom) end)

      err2 = assert_raise Error, fn -> cont2.({:cont, []}) end
      assert %Error{reason: :transport_error, detail: :boom} = err2
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
    end
  end

  describe "stream/2 credit grants" do
    test "raises within recv_timeout and kills a worker stalled arming the socket", %{tls: tls} do
      dev_cfg = %{id: 19, udid: "UDID-SYSLOG-19", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SYSLOG-19" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            enable_session_ssl?: false,
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_009,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      {:ok, ctrl} = Agent.start_link(fn -> :pass end)
      on_exit(fn -> if Process.alive?(ctrl), do: Agent.stop(ctrl) end)

      {:ok, conn} =
        Lockdown.open("UDID-SYSLOG-19", endpoint: {ep, ctrl}, transport: StallArmTransport)

      on_exit(fn -> Lockdown.stop(conn) end)
      assert :ok == Lockdown.start_session(conn)

      # Only sockets connected from here on stall when Server.Syslog arms them.
      Agent.update(ctrl, fn _ -> {:stall, test_pid} end)

      assert {:ok, stream} = Syslog.stream(conn, recv_timeout: 100)
      worker = stream.worker
      started = System.monotonic_time(:millisecond)

      assert_raise Error, ~r/timeout/i, fn -> Enum.to_list(stream) end
      assert System.monotonic_time(:millisecond) - started < 2_000
      assert_received {:stalled_worker, ^worker}
      refute Process.alive?(worker)
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
    end
  end

  describe "open/3, setopts/3, and stop/2 supervised push" do
    test "starts an unlinked :temporary Server.Syslog worker under Cordial.Syslog.Supervisor and custom supervisor",
         %{tls: tls} do
      dev_cfg = %{id: 20, udid: "UDID-PUSH-20", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-PUSH-20" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_010,
                ssl?: true,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      # 1. Default supervisor (Cordial.Syslog.Supervisor), TLS service, active: :once
      tag1 = make_ref()
      assert {:ok, pid1} = Syslog.open("UDID-PUSH-20", tag1, endpoint: ep)
      assert_receive {:syslog_peer_ready, peer1, :ssl}, 5_000

      {:links, links} = Process.info(self(), :links)
      refute pid1 in links

      assert Enum.any?(DynamicSupervisor.which_children(Cordial.Syslog.Supervisor), fn
               {_id, ^pid1, :worker, [Cordial.Server.Syslog]} -> true
               _ -> false
             end)

      send(peer1, {:send, <<"hello-tls", 0>>})
      assert_receive {^tag1, {:syslog, "hello-tls"}}, 5_000

      mon1 = Process.monitor(pid1)
      assert :ok == Syslog.stop(pid1)
      assert_receive {^tag1, :closed}, 5_000
      assert_receive {:syslog_peer_closed, :ssl}, 5_000
      assert_receive {:DOWN, ^mon1, :process, ^pid1, :normal}, 5_000
      # Idempotent stop
      assert :ok == Syslog.stop(pid1)
      assert {:error, %Error{reason: :closed}} = Syslog.setopts(pid1, active: :once)

      # 2. Custom supervisor + registered name + reused Lockdown session
      custom_sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})
      worker_name = :"cordial_syslog_#{System.unique_integer([:positive])}"

      {:ok, conn} = Lockdown.open("UDID-PUSH-20", endpoint: ep)
      on_exit(fn -> Lockdown.stop(conn) end)
      assert :ok == Lockdown.start_session(conn)

      tag2 = make_ref()

      assert {:ok, pid2} =
               Syslog.open(conn, tag2, supervisor: custom_sup, name: worker_name, active: true)

      assert_receive {:syslog_peer_ready, peer2, :ssl}, 5_000

      assert [{:undefined, ^pid2, :worker, [Cordial.Server.Syslog]}] =
               DynamicSupervisor.which_children(custom_sup)

      send(peer2, {:send, <<"named-1", 0, "named-2", 0>>})
      assert_receive {^tag2, {:syslog, "named-1"}}, 5_000
      assert_receive {^tag2, {:syslog, "named-2"}}, 5_000

      assert :ok == Syslog.stop(worker_name)
      assert_receive {^tag2, :closed}, 5_000
      assert_receive {:syslog_peer_closed, :ssl}, 5_000
      Sync.assert_no_children(custom_sup)

      # 3. Global atom-named worker stops cleanly on standalone nodes
      global_name = {:global, :"cordial_global_syslog_#{System.unique_integer([:positive])}"}
      tag3 = make_ref()

      assert {:ok, pid3} =
               Syslog.open(conn, tag3, supervisor: custom_sup, name: global_name, active: false)

      assert_receive {:syslog_peer_ready, _peer3, :ssl}, 5_000
      mon3 = Process.monitor(pid3)

      assert :ok == Syslog.stop(global_name)
      assert_receive {^tag3, :closed}, 5_000
      assert_receive {:syslog_peer_closed, :ssl}, 5_000
      assert_receive {:DOWN, ^mon3, :process, ^pid3, :normal}, 5_000
      Sync.assert_no_children(custom_sup)

      # Reused Lockdown session stays alive
      assert {:ok, "Mock iPhone"} = Lockdown.get_value(conn, key: "DeviceName")
    end

    test "enforces :once and integer :active backpressure with FIFO buffering and :passive notices",
         %{tls: tls} do
      dev_cfg = %{id: 21, udid: "UDID-PUSH-21", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-PUSH-21" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_011,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      custom_sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})
      tag = make_ref()

      # Start with active: 2
      assert {:ok, worker} =
               Syslog.open("UDID-PUSH-21", tag,
                 endpoint: ep,
                 supervisor: custom_sup,
                 active: 2
               )

      assert_receive {:syslog_peer_ready, peer, :tcp}, 5_000

      # Send 4 entries in a single coalesced write; only 2 are delivered before :passive
      send(peer, {:send, <<"e1", 0, "e2", 0, "e3", 0, "e4", 0>>})
      assert_receive {^tag, {:syslog, "e1"}}, 5_000
      assert_receive {^tag, {:syslog, "e2"}}, 5_000
      assert_receive {^tag, :passive}, 5_000
      refute_receive {^tag, {:syslog, "e3"}}, 100

      # Granting :once delivers exactly 1 buffered entry without emitting :passive
      assert :ok == Syslog.setopts(worker, active: :once)
      assert_receive {^tag, {:syslog, "e3"}}, 5_000
      refute_receive {^tag, :passive}, 100
      refute_receive {^tag, {:syslog, "e4"}}, 100

      # Granting active: 2 drains "e4" and waits for 1 more from the peer before :passive
      assert :ok == Syslog.setopts(worker, active: 2)
      assert_receive {^tag, {:syslog, "e4"}}, 5_000
      refute_receive {^tag, :passive}, 100

      # Adding active: 1 while 1 credit remains yields 2 total remaining credits
      assert :ok == Syslog.setopts(worker, active: 1)

      send(peer, {:send, <<"e5", 0, "e6", 0, "e7", 0>>})
      assert_receive {^tag, {:syslog, "e5"}}, 5_000
      assert_receive {^tag, {:syslog, "e6"}}, 5_000
      assert_receive {^tag, :passive}, 5_000
      refute_receive {^tag, {:syslog, "e7"}}, 100

      # Granting :once delivers the buffered "e7" without emitting :passive
      assert :ok == Syslog.setopts(worker, active: :once)
      assert_receive {^tag, {:syslog, "e7"}}, 5_000
      refute_receive {^tag, :passive}, 100

      # active: false holds new peer messages until re-armed
      send(peer, {:send, <<"e8", 0>>})
      refute_receive {^tag, {:syslog, "e8"}}, 100

      assert :ok == Syslog.setopts(worker, active: :once)
      assert_receive {^tag, {:syslog, "e8"}}, 5_000

      assert :ok == Syslog.stop(worker)
      assert_receive {^tag, :closed}, 5_000
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
    end

    test "delivers to custom :into consumer and closes socket + stops worker when consumer exits",
         %{tls: tls} do
      dev_cfg = %{id: 22, udid: "UDID-PUSH-22", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-PUSH-22" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_012,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      custom_sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})
      tag = make_ref()

      consumer =
        spawn(fn ->
          receive do
            {^tag, {:syslog, entry}} ->
              send(test_pid, {:consumer_got, entry})

              receive do
                :crash -> exit(:consumer_boom)
              end
          end
        end)

      assert {:ok, worker} =
               Syslog.open("UDID-PUSH-22", tag,
                 endpoint: ep,
                 supervisor: custom_sup,
                 into: consumer,
                 active: :once
               )

      assert_receive {:syslog_peer_ready, peer, :tcp}, 5_000
      worker_mon = Process.monitor(worker)

      send(peer, {:send, <<"for-consumer", 0>>})
      assert_receive {:consumer_got, "for-consumer"}, 5_000
      refute_receive {^tag, _}, 50

      # Crash the consumer -> worker closes device socket and exits :normal without restarting
      send(consumer, :crash)

      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      assert_receive {:DOWN, ^worker_mon, :process, ^worker, :normal}, 5_000
      Sync.assert_no_children(custom_sup)
    end

    test "cleans up channel and worker if :into consumer is already dead at open/3", %{tls: tls} do
      dev_cfg = %{id: 23, udid: "UDID-PUSH-23", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-PUSH-23" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_013,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      custom_sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})

      {dead_consumer, dead_mon} = spawn_monitor(fn -> :ok end)
      assert_receive {:DOWN, ^dead_mon, :process, ^dead_consumer, :normal}, 5_000

      assert {:error, %Error{}} =
               Syslog.open("UDID-PUSH-23", :dead_tag,
                 endpoint: ep,
                 supervisor: custom_sup,
                 into: dead_consumer
               )

      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_children(custom_sup)
    end

    test "delivers {tag, :closed} on peer close and {tag, {:error, %Error{}}} on framing error without restarting",
         %{tls: tls} do
      dev_cfg = %{id: 24, udid: "UDID-PUSH-24", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-PUSH-24" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_014,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      custom_sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})

      # 1. Peer closes stream cleanly
      tag1 = make_ref()

      assert {:ok, w1} =
               Syslog.open("UDID-PUSH-24", tag1,
                 endpoint: ep,
                 supervisor: custom_sup,
                 active: :once
               )

      assert_receive {:syslog_peer_ready, peer1, :tcp}, 5_000
      mon1 = Process.monitor(w1)

      send(peer1, :close)
      assert_receive {^tag1, :closed}, 5_000
      assert_receive {:DOWN, ^mon1, :process, ^w1, :normal}, 5_000
      Sync.assert_no_children(custom_sup)

      # 2. Framing error (oversized entry) delivers error, closes socket, does not crash caller
      tag2 = make_ref()

      assert {:ok, w2} =
               Syslog.open("UDID-PUSH-24", tag2,
                 endpoint: ep,
                 supervisor: custom_sup,
                 active: :once,
                 max_frame_size: 4
               )

      assert_receive {:syslog_peer_ready, peer2, :tcp}, 5_000
      mon2 = Process.monitor(w2)

      send(peer2, {:send, <<"12345", 0>>})

      assert_receive {^tag2, {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}}},
                     5_000

      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      assert_receive {:DOWN, ^mon2, :process, ^w2, :normal}, 5_000
      refute_receive {^tag2, :closed}, 50
      Sync.assert_no_children(custom_sup)
    end

    test "raises on invalid options and closes channel if supervisor start fails", %{tls: tls} do
      dev_cfg = %{id: 25, udid: "UDID-PUSH-25", connection_type: "USB"}
      test_pid = self()

      {mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-PUSH-25" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_015,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      assert_raise FunctionClauseError, fn -> Syslog.open("UDID-PUSH-25", :t, :bad) end

      for {key, value} <- [into: :not_a_pid, active: -1, max_frame_size: -1] do
        assert_raise ArgumentError, ~r/invalid #{inspect(key)}/, fn ->
          Syslog.open("UDID-PUSH-25", :t, [{:endpoint, ep}, {key, value}])
        end
      end

      # Reused Lockdown conn + malformed supervisor/name -> rejected before StartService
      {:ok, conn} = Lockdown.open("UDID-PUSH-25", endpoint: ep)
      on_exit(fn -> Lockdown.stop(conn) end)
      assert :ok == Lockdown.start_session(conn)
      MockUsbmuxd.clear_events(mock)

      assert_raise ArgumentError, ~r/invalid :supervisor/, fn ->
        Syslog.open(conn, :t, supervisor: 123)
      end

      assert_raise ArgumentError, ~r/invalid :name/, fn -> Syslog.open(conn, :t, name: 123) end

      refute Enum.any?(MockUsbmuxd.events(mock), &match?({:lockdown, "StartService", _, _}, &1))

      # Non-existent supervisor -> closes opened syslog channel cleanly
      assert {:error, %Error{reason: :supervisor_not_found, detail: :no_such_sup}} =
               Syslog.open(conn, :t, supervisor: :no_such_sup)

      assert_receive {:syslog_peer_closed, :tcp}, 5_000

      # setopts/stop raise on invalid opts and are safe on dead/remote servers
      assert_raise FunctionClauseError, fn -> Syslog.setopts(self(), :bad) end

      assert_raise ArgumentError, ~r/invalid :active/, fn ->
        Syslog.setopts(self(), active: -1)
      end

      assert_raise ArgumentError, ~r/invalid :other/, fn -> Syslog.setopts(self(), other: 1) end

      assert_raise ArgumentError, ~r/invalid :timeout/, fn ->
        Syslog.setopts(self(), [active: :once], -1)
      end

      assert_raise ArgumentError, ~r/invalid :timeout/, fn -> Syslog.stop(self(), -1) end

      assert {:error, %Error{reason: :closed}} =
               Syslog.setopts(:unregistered_syslog_worker, active: :once)

      assert :ok == Syslog.stop(:unregistered_syslog_worker)
      assert :ok == Syslog.stop({:remote_syslog, :"offline@127.0.0.1"})
    end

    test "preserves timeout error and kills stalled worker if attach blocks", %{tls: tls} do
      dev_cfg = %{id: 26, udid: "UDID-PUSH-26", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-PUSH-26" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            enable_session_ssl?: false,
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_016,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      {:ok, ctrl} = Agent.start_link(fn -> :pass end)
      on_exit(fn -> if Process.alive?(ctrl), do: Agent.stop(ctrl) end)

      {:ok, conn} =
        Lockdown.open("UDID-PUSH-26", endpoint: {ep, ctrl}, transport: StallArmTransport)

      on_exit(fn -> Lockdown.stop(conn) end)
      assert :ok == Lockdown.start_session(conn)

      # Only sockets connected from here on stall when Server.Syslog arms them.
      Agent.update(ctrl, fn _ -> {:stall, test_pid} end)
      custom_sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})

      assert {:error, %Error{reason: :timeout}} =
               Syslog.open(conn, :stalled_tag, supervisor: custom_sup, timeout: 500)

      assert_receive {:stalled_worker, worker_pid}, 5_000
      mon = Process.monitor(worker_pid)
      assert_receive {:DOWN, ^mon, :process, ^worker_pid, _reason}, 5_000
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_children(custom_sup)
      refute_receive {:stalled_tag, _}, 50
    end

    test "closes channel when {:via, ...} supervisor lookup fails or raises", %{tls: tls} do
      dev_cfg = %{id: 27, udid: "UDID-PUSH-27", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-PUSH-27" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_017,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      {:ok, conn} = Lockdown.open("UDID-PUSH-27", endpoint: ep)
      on_exit(fn -> Lockdown.stop(conn) end)
      assert :ok == Lockdown.start_session(conn)

      # 1. A missing Registry is a malformed supervisor reference: its ArgumentError
      #    propagates, and the already-opened channel is closed first.
      missing_reg = :"cordial_missing_registry_#{System.unique_integer([:positive])}"
      via_missing = {:via, Registry, {missing_reg, :syslog_sup}}

      assert_raise ArgumentError, ~r/unknown registry/, fn ->
        Syslog.open(conn, :t, supervisor: via_missing)
      end

      assert_receive {:syslog_peer_closed, :tcp}, 5_000

      # 2. Unexpected raise from custom :via module still closes the channel before propagating.
      assert_raise RuntimeError, "via lookup boom", fn ->
        Syslog.open(conn, :t, supervisor: {:via, RaisingVia, :syslog_sup})
      end

      assert_receive {:syslog_peer_closed, :tcp}, 5_000

      # 3. An ArgumentError from a custom :via module is not mistaken for a bad
      #    option: it propagates unchanged.
      assert_raise ArgumentError, "via resolver bug", fn ->
        Syslog.open(conn, :t, supervisor: {:via, ArgumentErrorVia, :syslog_sup})
      end

      assert_receive {:syslog_peer_closed, :tcp}, 5_000
    end

    test "cleans up unattached worker and socket if opener dies before attach/3, and keeps worker alive if opener exits after attach/3",
         %{tls: tls} do
      dev_cfg = %{id: 28, udid: "UDID-PUSH-28", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-PUSH-28" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_018,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      {:ok, ctrl} = Agent.start_link(fn -> :pass end)
      on_exit(fn -> if Process.alive?(ctrl), do: Agent.stop(ctrl) end)

      {:ok, conn} =
        Lockdown.open("UDID-PUSH-28", endpoint: {ep, ctrl}, transport: StallArmTransport)

      on_exit(fn -> Lockdown.stop(conn) end)
      assert :ok == Lockdown.start_session(conn)

      custom_sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})

      consumer =
        spawn(fn ->
          loop = fn loop ->
            receive do
              :stop ->
                :ok

              msg ->
                send(test_pid, {:consumer_msg, msg})
                loop.(loop)
            end
          end

          loop.(loop)
        end)

      on_exit(fn -> if Process.alive?(consumer), do: send(consumer, :stop) end)

      # 1. Opener is killed after socket ownership transfer but before attach/3:
      #    worker stops :normal, closes the transferred socket, and does not notify :into.
      Agent.update(ctrl, fn _ -> {:pause_after_transfer, test_pid} end)
      tag1 = make_ref()

      opener1 =
        spawn(fn ->
          Syslog.open(conn, tag1, supervisor: custom_sup, into: consumer, active: :once)
        end)

      assert_receive {:syslog_peer_ready, _peer1, :tcp}, 5_000
      assert_receive {:ownership_transferred, worker1, ^opener1}, 5_000
      worker1_mon = Process.monitor(worker1)

      Process.exit(opener1, :kill)

      assert_receive {:DOWN, ^worker1_mon, :process, ^worker1, :normal}, 5_000
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      refute_receive {:consumer_msg, _}, 50
      Sync.assert_no_children(custom_sup)

      # 2. Once attach/3 completes, opener exiting does not stop the worker;
      #    the long-lived :into consumer remains in charge.
      Agent.update(ctrl, fn _ -> :pass end)
      tag2 = make_ref()

      {opener2, opener2_mon} =
        spawn_monitor(fn ->
          {:ok, worker} =
            Syslog.open(conn, tag2, supervisor: custom_sup, into: consumer, active: :once)

          send(test_pid, {:opened, worker})
        end)

      assert_receive {:syslog_peer_ready, peer2, :tcp}, 5_000
      assert_receive {:opened, worker2}, 5_000
      assert_receive {:DOWN, ^opener2_mon, :process, ^opener2, :normal}, 5_000

      assert Process.alive?(worker2)
      send(peer2, {:send, <<"after-opener-exit", 0>>})
      assert_receive {:consumer_msg, {^tag2, {:syslog, "after-opener-exit"}}}, 5_000

      # Exiting the :into consumer now closes the socket and stops the worker.
      worker2_mon = Process.monitor(worker2)
      send(consumer, :stop)
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      assert_receive {:DOWN, ^worker2_mon, :process, ^worker2, :normal}, 5_000
      Sync.assert_no_children(custom_sup)
    end

    test "closes channel without starting worker when setup budget expires before start_child",
         %{tls: tls} do
      dev_cfg = %{id: 29, udid: "UDID-PUSH-29", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-PUSH-29" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            enable_session_ssl?: false,
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_019,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      {:ok, ctrl} = Agent.start_link(fn -> :pass end)
      on_exit(fn -> if Process.alive?(ctrl), do: Agent.stop(ctrl) end)

      {:ok, conn} =
        Lockdown.open("UDID-PUSH-29", endpoint: {ep, ctrl}, transport: StallArmTransport)

      on_exit(fn -> Lockdown.stop(conn) end)
      assert :ok == Lockdown.start_session(conn)

      custom_sup = start_supervised!({DynamicSupervisor, strategy: :one_for_one})

      on_exit(fn ->
        if Process.alive?(custom_sup) do
          :erlang.trace(custom_sup, false, [:procs])
          :sys.resume(custom_sup)
        end
      end)

      # Let open_service finish opening the service socket, then exhaust the remaining
      # setup budget right before attach_to_worker calls start_child/2.
      Agent.update(ctrl, fn _ -> {:delay_payload, 600} end)
      :erlang.trace(custom_sup, true, [:procs])
      :sys.suspend(custom_sup)

      assert {:error, %Error{reason: :timeout}} =
               Syslog.open(conn, :expired_tag, supervisor: custom_sup, timeout: 500)

      assert_receive {:syslog_peer_ready, _peer, :tcp}, 5_000
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      :sys.resume(custom_sup)
      refute_receive {:trace, ^custom_sup, :spawn, _, _}, 100
      Sync.assert_no_children(custom_sup)
    end
  end
end
