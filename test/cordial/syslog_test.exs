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

    def setopts({sock, {:stall_after, allow_count, counter, notify_pid}}, opts) do
      if :atomics.add_get(counter, 1, 1) > allow_count do
        Kernel.send(notify_pid, {:stalled_worker, self()})
        Process.sleep(:infinity)
      else
        Socket.setopts(sock, opts)
      end
    end

    def setopts({sock, {:error_after, allow_count, counter, err}}, opts) do
      if :atomics.add_get(counter, 1, 1) > allow_count do
        {:error, err}
      else
        Socket.setopts(sock, opts)
      end
    end

    def setopts({sock, {:pause_setopts, notify_pid}}, opts) do
      ref = make_ref()
      Kernel.send(notify_pid, {:setopts_paused, self(), ref})

      receive do
        {:resume_setopts, ^ref} -> Socket.setopts(sock, opts)
      end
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
    def close({_sock, {:stall_close, notify_pid}}) do
      Kernel.send(notify_pid, {:stalled_close, self()})
      Process.sleep(:infinity)
    end

    def close({sock, {:pause_close, notify_pid}}) do
      ref = make_ref()
      Kernel.send(notify_pid, {:close_paused, self(), ref})

      receive do
        {:resume_close, ^ref} -> Socket.close(sock)
      end
    end

    def close({sock, _mode}), do: Socket.close(sock)

    @impl true
    def handle_msg(msg, {sock, _mode}), do: Socket.handle_msg(msg, sock)
  end

  defmodule RaisingVia do
    def whereis_name(_name), do: raise("via lookup boom")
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

  defp open_session(target, opts) do
    with {:ok, conn} <- Lockdown.connect(target, opts), do: Lockdown.start_session(conn)
  end

  defp start_mock(opts) do
    {:ok, mock} = MockUsbmuxd.start_link(opts)
    on_exit(fn -> MockUsbmuxd.stop(mock) end)
    {mock, MockUsbmuxd.endpoint(mock)}
  end

  # Ensures the monitor signal has been processed by `pid` before the caller
  # signals a different process that causes `pid` to exit.
  defp monitor_registered(pid) do
    ref = Process.monitor(pid)
    assert {:monitored_by, pids} = Process.info(pid, :monitored_by)
    assert self() in pids
    ref
  end

  defp has_stream_pdict_entry? do
    Enum.any?(Process.get(), fn {key, _val} ->
      is_tuple(key) and elem(key, 0) == Cordial.Syslog.Stream
    end)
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

      {:send_sync, bin, ref} ->
        :ok = send_peer(mode, sock, bin)
        send(test_pid, {:syslog_peer_sent, ref})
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

      assert {:ok, stream} = Syslog.stream(dev_struct, endpoint: ep)

      assert stream.worker in Sync.syslog_workers(stream.tag)

      assert Enum.any?(DynamicSupervisor.which_children(Cordial.Syslog.Supervisor), fn
               {_id, worker, :worker, [Cordial.Server.Syslog]} -> worker == stream.worker
               _ -> false
             end)

      assert Enum.to_list(stream) == ["partial-1", "second", "third"]
      assert_receive {:syslog_eof_sent, :tcp}, 5_000
      Sync.assert_no_syslog_workers(stream.tag)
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

      {:ok, conn} = open_session("UDID-SYSLOG-11", endpoint: ep)
      on_exit(fn -> Lockdown.close(conn) end)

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

      # 6. Prefixes spanning batch boundaries (32, 35, and 64 valid entries + oversized entry)
      #    yield all valid entries in order before raising the framing error, and early halt at
      #    32 or 34 on 35 entries yields cleanly without raising.
      for count <- [32, 35, 64] do
        entries = for i <- 1..count, do: "e#{i}"
        payload = Enum.map_join(entries, &(&1 <> <<0>>)) <> <<"12345", 0>>

        assert {:ok, stream_n} = Syslog.stream("UDID-SYSLOG-13", endpoint: ep, max_frame_size: 4)
        assert_receive {:syslog_peer_ready, peer_n, :tcp}, 5_000
        send(peer_n, {:send, payload})

        collected = Agent.start_link(fn -> [] end) |> elem(1)

        err_n =
          assert_raise Error, fn ->
            Enum.each(stream_n, fn entry ->
              Agent.update(collected, &[entry | &1])
            end)
          end

        assert %Error{reason: :invalid_frame, detail: :frame_too_large} = err_n
        assert Enum.reverse(Agent.get(collected, & &1)) == entries
        Agent.stop(collected)
        assert_receive {:syslog_peer_closed, :tcp}, 5_000
        Sync.assert_no_syslog_workers(stream_n.tag)
      end

      entries35 = for i <- 1..35, do: "e#{i}"
      payload35 = Enum.map_join(entries35, &(&1 <> <<0>>)) <> <<"12345", 0>>

      for take_n <- [32, 34] do
        assert {:ok, stream_take} =
                 Syslog.stream("UDID-SYSLOG-13", endpoint: ep, max_frame_size: 4)

        assert_receive {:syslog_peer_ready, peer_take, :tcp}, 5_000
        send(peer_take, {:send, payload35})

        assert Enum.take(stream_take, take_n) == Enum.take(entries35, take_n)
        assert_receive {:syslog_peer_closed, :tcp}, 5_000
        Sync.assert_no_syslog_workers(stream_take.tag)
        refute_received {_, _}
      end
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

      assert_raise ArgumentError, fn -> Syslog.stream("UDID-SYSLOG-14", :bad) end

      assert_raise ArgumentError, ~r/invalid :max_frame_size/, fn ->
        Syslog.stream("UDID-SYSLOG-14", endpoint: ep, max_frame_size: -1)
      end

      assert_raise ArgumentError, ~r/invalid :recv_timeout/, fn ->
        Syslog.stream("UDID-SYSLOG-14", endpoint: ep, recv_timeout: -1)
      end

      assert_raise ArgumentError, ~r/invalid :supervisor/, fn ->
        Syslog.stream("UDID-SYSLOG-14", endpoint: ep, supervisor: Cordial.Syslog.Supervisor)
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

      {:ok, conn} = open_session("UDID-SYSLOG-15", endpoint: ep)
      on_exit(fn -> Lockdown.close(conn) end)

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
        open_session("UDID-SYSLOG-16",
          endpoint: {ep, close_counter},
          transport: CloseCountTransport
        )

      on_exit(fn -> Lockdown.close(conn) end)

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

    test "close/1 demonitors and flushes abandoned suspended enumerations without touching caller monitors or leaking process dictionary state",
         %{tls: tls} do
      dev_cfg = %{id: 44, udid: "UDID-SYSLOG-44", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SYSLOG-44" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_044,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      {:ok, session} = open_session("UDID-SYSLOG-44", endpoint: ep)
      on_exit(fn -> Lockdown.close(session) end)

      # 1. Direct stream/2 + abandoned suspended continuation + close/1 leaves
      #    no stray :DOWN, preserves an independent caller monitor, cleans the
      #    process dictionary, and lets a later resumed continuation halt cleanly.
      assert {:ok, stream1} = Syslog.stream(session)
      assert_receive {:syslog_peer_ready, peer1, :tcp}, 5_000
      worker1 = stream1.worker
      tag1 = stream1.tag
      caller_mon1 = monitor_registered(worker1)

      ref1 = make_ref()
      send(peer1, {:send_sync, <<"first", 0, "second", 0>>, ref1})
      assert_receive {:syslog_peer_sent, ^ref1}, 5_000

      assert {:suspended, ["first"], cont1} =
               Enumerable.reduce(stream1, {:cont, []}, fn entry, acc ->
                 {:suspend, [entry | acc]}
               end)

      # Resuming a suspended continuation from another process raises
      # ArgumentError without stopping the owner's worker.
      other_result =
        Task.async(fn ->
          try do
            cont1.({:cont, ["first"]})
          rescue
            e in ArgumentError -> {:raised, e.message}
          end
        end)
        |> Task.await(5_000)

      assert {:raised, msg} = other_result
      assert msg =~ "only be enumerated by the process"
      assert Process.alive?(worker1)

      assert has_stream_pdict_entry?()
      assert :ok == Syslog.close(stream1)
      refute has_stream_pdict_entry?()
      refute Process.alive?(worker1)
      assert_receive {:DOWN, ^caller_mon1, :process, ^worker1, :normal}, 5_000
      refute_received {:DOWN, _, :process, ^worker1, _}
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(tag1)
      refute_received {^tag1, _}

      # Resuming or halting the abandoned continuation after close/1 halts
      # immediately without blocking or leaking process dictionary state.
      assert {:halted, ["first"]} = cont1.({:cont, ["first"]})
      assert {:halted, []} = cont1.({:halt, []})
      refute has_stream_pdict_entry?()
      refute_received {:DOWN, _, :process, ^worker1, _}

      # 2. Worker crashing/exiting while a continuation is suspended queues
      #    both monitors' :DOWN messages before close/1; close/1 flushes only
      #    the stream's :DOWN and preserves the caller's monitor :DOWN.
      assert {:ok, stream2} = Syslog.stream(session)
      assert_receive {:syslog_peer_ready, _peer2, :tcp}, 5_000
      worker2 = stream2.worker
      tag2 = stream2.tag
      caller_mon2 = monitor_registered(worker2)

      assert {:suspended, [], _cont2} =
               Enumerable.reduce(stream2, {:suspend, []}, fn entry, acc ->
                 {:cont, [entry | acc]}
               end)

      assert has_stream_pdict_entry?()
      Process.exit(worker2, :kill)

      Sync.wait_until(fn ->
        {:messages, msgs} = Process.info(self(), :messages)
        Enum.count(msgs, &match?({:DOWN, _, :process, ^worker2, :killed}, &1)) == 2
      end)

      assert :ok == Syslog.close(stream2)
      refute has_stream_pdict_entry?()
      assert_received {:DOWN, ^caller_mon2, :process, ^worker2, :killed}
      refute_received {:DOWN, _, :process, ^worker2, _}
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(tag2)
      refute_received {^tag2, _}

      # 3. Multiple abandoned suspended continuations on the same stream are
      #    all demonitored and flushed by close/1.
      assert {:ok, stream3} = Syslog.stream(session)
      assert_receive {:syslog_peer_ready, _peer3, :tcp}, 5_000
      worker3 = stream3.worker
      tag3 = stream3.tag
      caller_mon3 = monitor_registered(worker3)

      assert {:suspended, [], cont3a} =
               Enumerable.reduce(stream3, {:suspend, []}, fn entry, acc ->
                 {:cont, [entry | acc]}
               end)

      assert {:suspended, [], cont3b} =
               Enumerable.reduce(stream3, {:suspend, []}, fn entry, acc ->
                 {:cont, [entry | acc]}
               end)

      assert has_stream_pdict_entry?()
      assert :ok == Syslog.close(stream3)
      refute has_stream_pdict_entry?()
      assert_receive {:DOWN, ^caller_mon3, :process, ^worker3, :normal}, 5_000
      refute_received {:DOWN, _, :process, ^worker3, _}
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(tag3)
      refute_received {^tag3, _}
      assert {:halted, []} = cont3a.({:cont, []})
      assert {:halted, []} = cont3b.({:halt, []})
      refute has_stream_pdict_entry?()

      # 4. Normal EOF and early halt also leave no process dictionary entries.
      assert {:ok, stream4} = Syslog.stream(session)
      assert_receive {:syslog_peer_ready, peer4, :tcp}, 5_000
      send(peer4, {:send, <<"eof-entry", 0>>})
      send(peer4, :close)
      assert Enum.to_list(stream4) == ["eof-entry"]
      refute has_stream_pdict_entry?()
      Sync.assert_no_syslog_workers(stream4.tag)

      assert {:ok, stream5} = Syslog.stream(session)
      assert_receive {:syslog_peer_ready, peer5, :tcp}, 5_000
      send(peer5, {:send, <<"take-1", 0, "take-2", 0>>})
      assert Enum.take(stream5, 1) == ["take-1"]
      refute has_stream_pdict_entry?()
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(stream5.tag)
    end
  end

  describe "with_stream/2,3 scoped blocking pull" do
    test "returns callback result, cleans up on ignored, zero-take, early-halt, and EOF streams, and preserves borrowed session",
         %{tls: tls} do
      dev_cfg = %{id: 40, udid: "UDID-WITH-STREAM-40", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-WITH-STREAM-40" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_040,
                ssl?: true,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      {:ok, session} = open_session("UDID-WITH-STREAM-40", endpoint: ep)
      on_exit(fn -> Lockdown.close(session) end)

      # 1. Ignored stream (callback returns the stream struct itself without enumerating)
      #    using arity 2 on a borrowed session: cleans up worker/socket/mailbox and
      #    enumerating afterwards yields [] without error.
      returned_stream =
        Syslog.with_stream(session, fn stream ->
          send(test_pid, {:stream_handle, stream})
          assert_receive {:syslog_peer_ready, _peer1, :ssl}, 5_000
          assert stream.worker in Sync.syslog_workers(stream.tag)
          stream
        end)

      returned_tag = returned_stream.tag
      assert_received {:stream_handle, ^returned_stream}
      assert_receive {:syslog_peer_closed, :ssl}, 5_000
      refute Process.alive?(returned_stream.worker)
      Sync.assert_no_syslog_workers(returned_tag)
      refute_received {^returned_tag, _}
      assert Enum.to_list(returned_stream) == []

      # 2. Zero take (Enum.take(stream, 0) never calls Enumerable.reduce/3)
      zero_result =
        Syslog.with_stream(session, [recv_timeout: 5_000], fn stream ->
          send(test_pid, {:stream_meta, :zero, stream.worker, stream.tag})
          assert_receive {:syslog_peer_ready, peer2, :ssl}, 5_000
          zero_ref = make_ref()
          send(peer2, {:send_sync, <<"unread", 0>>, zero_ref})
          assert_receive {:syslog_peer_sent, ^zero_ref}, 5_000
          Enum.take(stream, 0)
        end)

      assert zero_result == []
      assert_received {:stream_meta, :zero, zero_worker, zero_tag}
      assert_receive {:syslog_peer_closed, :ssl}, 5_000
      refute Process.alive?(zero_worker)
      Sync.assert_no_syslog_workers(zero_tag)
      refute_received {^zero_tag, _}

      # 3. Early halt (Enum.take(stream, 2))
      halt_result =
        Syslog.with_stream(session, [recv_timeout: 5_000], fn stream ->
          send(test_pid, {:stream_meta, :halt, stream.worker, stream.tag})
          assert_receive {:syslog_peer_ready, peer3, :ssl}, 5_000
          send(peer3, {:send, <<"one", 0, "two", 0, "three", 0>>})
          Enum.take(stream, 2)
        end)

      assert halt_result == ["one", "two"]
      assert_received {:stream_meta, :halt, halt_worker, halt_tag}
      assert_receive {:syslog_peer_closed, :ssl}, 5_000
      refute Process.alive?(halt_worker)
      Sync.assert_no_syslog_workers(halt_tag)
      refute_received {^halt_tag, _}

      # 4. EOF (Enum.to_list(stream))
      eof_result =
        Syslog.with_stream(session, [recv_timeout: 5_000], fn stream ->
          send(test_pid, {:stream_meta, :eof, stream.worker, stream.tag})
          assert_receive {:syslog_peer_ready, peer4, :ssl}, 5_000
          send(peer4, {:send, <<"a", 0, "b", 0>>})
          send(peer4, :close)
          Enum.to_list(stream)
        end)

      assert eof_result == ["a", "b"]
      assert_received {:stream_meta, :eof, eof_worker, eof_tag}
      refute Process.alive?(eof_worker)
      Sync.assert_no_syslog_workers(eof_tag)
      refute_received {^eof_tag, _}

      # Borrowed session remains open and usable after all four scoped streams.
      assert {:ok, "Mock iPhone"} = Lockdown.get_value(session, key: "DeviceName")
    end

    test "propagates callback raise, exit, throw, and enumeration errors after cleanup",
         %{tls: tls} do
      dev_cfg = %{id: 41, udid: "UDID-WITH-STREAM-41", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-WITH-STREAM-41" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_041,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      # 1. Callback raise
      assert_raise RuntimeError, "callback boom", fn ->
        Syslog.with_stream("UDID-WITH-STREAM-41", [endpoint: ep], fn stream ->
          send(test_pid, {:stream_meta, :raise, stream.worker, stream.tag})
          assert_receive {:syslog_peer_ready, _peer, :tcp}, 5_000
          raise "callback boom"
        end)
      end

      assert_received {:stream_meta, :raise, w1, tag1}
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      refute Process.alive?(w1)
      Sync.assert_no_syslog_workers(tag1)
      refute_received {^tag1, _}

      # 2. Callback exit
      assert catch_exit(
               Syslog.with_stream("UDID-WITH-STREAM-41", [endpoint: ep], fn stream ->
                 send(test_pid, {:stream_meta, :exit, stream.worker, stream.tag})
                 assert_receive {:syslog_peer_ready, _peer, :tcp}, 5_000
                 exit(:callback_exit)
               end)
             ) == :callback_exit

      assert_received {:stream_meta, :exit, w2, tag2}
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      refute Process.alive?(w2)
      Sync.assert_no_syslog_workers(tag2)
      refute_received {^tag2, _}

      # 3. Callback throw
      assert catch_throw(
               Syslog.with_stream("UDID-WITH-STREAM-41", [endpoint: ep], fn stream ->
                 send(test_pid, {:stream_meta, :throw, stream.worker, stream.tag})
                 assert_receive {:syslog_peer_ready, _peer, :tcp}, 5_000
                 throw(:callback_throw)
               end)
             ) == :callback_throw

      assert_received {:stream_meta, :throw, w3, tag3}
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      refute Process.alive?(w3)
      Sync.assert_no_syslog_workers(tag3)
      refute_received {^tag3, _}

      # 4. Enumeration error (%Cordial.Error{})
      err =
        assert_raise Error, fn ->
          Syslog.with_stream(
            "UDID-WITH-STREAM-41",
            [endpoint: ep, max_frame_size: 4],
            fn stream ->
              send(test_pid, {:stream_meta, :enum_err, stream.worker, stream.tag})
              assert_receive {:syslog_peer_ready, peer, :tcp}, 5_000
              send(peer, {:send, <<"12345", 0>>})
              Enum.to_list(stream)
            end
          )
        end

      assert %Error{reason: :invalid_frame, detail: :frame_too_large} = err
      assert_received {:stream_meta, :enum_err, w4, tag4}
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      refute Process.alive?(w4)
      Sync.assert_no_syslog_workers(tag4)
      refute_received {^tag4, _}
    end

    test "skips callback and returns setup error unchanged when stream setup fails", %{tls: tls} do
      dev_cfg = %{id: 42, udid: "UDID-WITH-STREAM-42", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-WITH-STREAM-42" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts
        )

      assert {:error, %Error{reason: :lockdown_error, detail: "InvalidService"}} =
               Syslog.with_stream("UDID-WITH-STREAM-42", [endpoint: ep], fn _stream ->
                 send(test_pid, :callback_ran)
                 :should_not_run
               end)

      refute_received :callback_ran
    end

    test "bounds cleanup inside with_stream/3 when worker stalls rearming setopts/2", %{tls: tls} do
      dev_cfg = %{id: 43, udid: "UDID-WITH-STREAM-43", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-WITH-STREAM-43" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            enable_session_ssl?: false,
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_043,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      {:ok, ctrl} = Agent.start_link(fn -> :pass end)
      on_exit(fn -> if Process.alive?(ctrl), do: Agent.stop(ctrl) end)

      {:ok, session} =
        open_session("UDID-WITH-STREAM-43", endpoint: {ep, ctrl}, transport: StallArmTransport)

      on_exit(fn -> Lockdown.close(session) end)

      counter = :atomics.new(1, signed: false)
      Agent.update(ctrl, fn _ -> {:stall_after, 1, counter, test_pid} end)

      # 1. Stalled worker during enumeration with bounded recv_timeout: raises
      #    :timeout promptly, kills worker, closes socket, flushes messages.
      err =
        assert_raise Error, fn ->
          Syslog.with_stream(session, [recv_timeout: 500], fn stream ->
            worker_mon = monitor_registered(stream.worker)
            send(test_pid, {:stream_meta, :stall, stream.worker, stream.tag, worker_mon})
            assert_receive {:syslog_peer_ready, peer, :tcp}, 5_000
            ref = make_ref()
            send(peer, {:send_sync, <<"first-entry", 0>>, ref})
            assert_receive {:syslog_peer_sent, ^ref}, 5_000
            started = System.monotonic_time(:millisecond)
            send(test_pid, {:stall_started, started})
            Enum.each(stream, fn entry -> send(test_pid, {:yielded, entry}) end)
          end)
        end

      finished = System.monotonic_time(:millisecond)
      assert_received {:stall_started, started}
      assert %Error{reason: :timeout} = err
      assert finished - started < 2_000
      assert :atomics.get(counter, 1) == 2
      assert_received {:stream_meta, :stall, worker, tag, worker_mon}
      assert_received {:yielded, "first-entry"}
      assert_received {:stalled_worker, ^worker}
      refute Process.alive?(worker)
      assert_receive {:DOWN, ^worker_mon, :process, ^worker, :killed}, 5_000
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(tag)
      refute_received {^tag, _}

      # 2. Callback suspends after the first entry and returns without halting,
      #    so Stream's own teardown never runs — with_stream's own after close/1
      #    must kill the stalled worker within the bounded stop timeout.
      counter2 = :atomics.new(1, signed: false)
      Agent.update(ctrl, fn _ -> {:stall_after, 1, counter2, test_pid} end)

      assert {:suspended, ["first-entry"], _cont} =
               Syslog.with_stream(session, [recv_timeout: 5_000], fn stream ->
                 worker2 = stream.worker
                 worker_mon2 = monitor_registered(worker2)
                 send(test_pid, {:stream_meta, :stall2, worker2, stream.tag, worker_mon2})
                 assert_receive {:syslog_peer_ready, peer2, :tcp}, 5_000
                 ref2 = make_ref()
                 send(peer2, {:send_sync, <<"first-entry", 0, "left-in-mailbox", 0>>, ref2})
                 assert_receive {:syslog_peer_sent, ^ref2}, 5_000

                 suspended =
                   Enumerable.reduce(stream, {:cont, []}, fn entry, acc ->
                     {:suspend, [entry | acc]}
                   end)

                 assert_receive {:stalled_worker, ^worker2}, 5_000
                 send(test_pid, {:stall2_started, System.monotonic_time(:millisecond)})
                 suspended
               end)

      finished2 = System.monotonic_time(:millisecond)
      assert_received {:stall2_started, started2}
      assert finished2 - started2 < 2_000
      assert :atomics.get(counter2, 1) == 2
      assert_received {:stream_meta, :stall2, worker2, tag2, worker_mon2}
      refute Process.alive?(worker2)
      assert_receive {:DOWN, ^worker_mon2, :process, ^worker2, :killed}, 5_000
      refute_received {:DOWN, _, :process, ^worker2, _}
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(tag2)
      refute_received {^tag2, _}
      refute has_stream_pdict_entry?()

      # Borrowed session stays usable after stalled-worker cleanup.
      assert {:ok, "Mock iPhone"} = Lockdown.get_value(session, key: "DeviceName")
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
        open_session("UDID-SYSLOG-19", endpoint: {ep, ctrl}, transport: StallArmTransport)

      on_exit(fn -> Lockdown.close(conn) end)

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

    test "bounds cleanup when transport.setopts/2 stalls while rearming after the first entry",
         %{tls: tls} do
      dev_cfg = %{id: 30, udid: "UDID-SYSLOG-30", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SYSLOG-30" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            enable_session_ssl?: false,
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_020,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      {:ok, ctrl} = Agent.start_link(fn -> :pass end)
      on_exit(fn -> if Process.alive?(ctrl), do: Agent.stop(ctrl) end)

      {:ok, conn} =
        open_session("UDID-SYSLOG-30", endpoint: {ep, ctrl}, transport: StallArmTransport)

      on_exit(fn -> Lockdown.close(conn) end)

      # 1. Stall on the second setopts/2 call (rearming after delivering the first entry)
      #    while consuming with a bounded recv_timeout: raises :timeout promptly, kills the
      #    stalled worker, closes the socket, and flushes stream messages.
      counter1 = :atomics.new(1, signed: false)
      Agent.update(ctrl, fn _ -> {:stall_after, 1, counter1, test_pid} end)

      assert {:ok, stream1} = Syslog.stream(conn, recv_timeout: 500)
      assert_receive {:syslog_peer_ready, peer1, :tcp}, 5_000
      worker1 = stream1.worker
      tag1 = stream1.tag
      worker1_mon = monitor_registered(worker1)

      ref1 = make_ref()
      send(peer1, {:send_sync, <<"first-entry", 0>>, ref1})
      assert_receive {:syslog_peer_sent, ^ref1}, 5_000
      started1 = System.monotonic_time(:millisecond)

      err1 =
        assert_raise Error, fn ->
          Enum.each(stream1, fn entry -> send(test_pid, {:yielded, entry}) end)
        end

      elapsed1 = System.monotonic_time(:millisecond) - started1
      assert %Error{reason: :timeout} = err1
      assert elapsed1 < 2_000
      assert :atomics.get(counter1, 1) == 2
      assert_received {:yielded, "first-entry"}
      assert_received {:stalled_worker, ^worker1}
      refute Process.alive?(worker1)
      assert_receive {:DOWN, ^worker1_mon, :process, ^worker1, :killed}, 5_000
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(tag1)
      refute_received {^tag1, _}

      # 2. Enum.to_list/1 with a bounded recv_timeout also returns promptly on a
      #    post-first-entry stall.
      counter2 = :atomics.new(1, signed: false)
      Agent.update(ctrl, fn _ -> {:stall_after, 1, counter2, test_pid} end)

      assert {:ok, stream2} = Syslog.stream(conn, recv_timeout: 500)
      assert_receive {:syslog_peer_ready, peer2, :tcp}, 5_000
      worker2 = stream2.worker
      tag2 = stream2.tag
      worker2_mon = monitor_registered(worker2)

      ref2 = make_ref()
      send(peer2, {:send_sync, <<"before-stall", 0>>, ref2})
      assert_receive {:syslog_peer_sent, ^ref2}, 5_000
      started2 = System.monotonic_time(:millisecond)

      err2 = assert_raise Error, fn -> Enum.to_list(stream2) end

      elapsed2 = System.monotonic_time(:millisecond) - started2
      assert %Error{reason: :timeout} = err2
      assert elapsed2 < 2_000
      assert :atomics.get(counter2, 1) == 2
      assert_received {:stalled_worker, ^worker2}
      refute Process.alive?(worker2)
      assert_receive {:DOWN, ^worker2_mon, :process, ^worker2, :killed}, 5_000
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(tag2)
      refute_received {^tag2, _}

      # 3. Early halt (Enum.take/2) while worker is stalled rearming still bounds cleanup
      #    and flushes already-delivered excess entries from the caller's mailbox.
      counter3 = :atomics.new(1, signed: false)
      Agent.update(ctrl, fn _ -> {:stall_after, 1, counter3, test_pid} end)

      assert {:ok, stream3} = Syslog.stream(conn)
      assert_receive {:syslog_peer_ready, peer3, :tcp}, 5_000
      worker3 = stream3.worker
      tag3 = stream3.tag
      worker3_mon = monitor_registered(worker3)

      ref3 = make_ref()
      send(peer3, {:send_sync, <<"take-one", 0, "left-in-mailbox", 0>>, ref3})
      assert_receive {:syslog_peer_sent, ^ref3}, 5_000
      started3 = System.monotonic_time(:millisecond)

      assert Enum.take(stream3, 1) == ["take-one"]

      elapsed3 = System.monotonic_time(:millisecond) - started3
      assert elapsed3 < 2_000
      assert :atomics.get(counter3, 1) == 2
      assert_received {:stalled_worker, ^worker3}
      refute Process.alive?(worker3)
      assert_receive {:DOWN, ^worker3_mon, :process, ^worker3, :killed}, 5_000
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(tag3)
      refute_received {^tag3, _}
    end

    test "stops a healthy quiet device gracefully via terminate/2 on recv_timeout (TCP and silent TLS)",
         %{tls: tls} do
      dev_cfg = %{id: 31, udid: "UDID-SYSLOG-31", connection_type: "USB"}
      test_pid = self()

      # Silent TLS peer: keeps the TLS socket passive so Socket.close/1 hits its full
      # 50 ms TLS close cap before completing, verifying terminate/2 still finishes
      # cleanly within Stream's bounded stop timeout.
      silent_tls_handler = fn :ssl, _sock ->
        send(test_pid, {:silent_tls_peer_ready, self()})

        receive do
          :release -> :ok
        after
          5_000 -> :ok
        end
      end

      {_mock, ep_tcp} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SYSLOG-31" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_021,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      {_mock_tls, ep_tls} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SYSLOG-31" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_022,
                ssl?: true,
                handler: silent_tls_handler
              }
            }
          }
        )

      # 1. Healthy quiet TCP device hitting recv_timeout runs terminate/2 and closes socket.
      tcp_closes = :atomics.new(1, signed: false)

      {:ok, tcp_conn} =
        open_session("UDID-SYSLOG-31",
          endpoint: {ep_tcp, tcp_closes},
          transport: CloseCountTransport
        )

      on_exit(fn -> Lockdown.close(tcp_conn) end)

      :atomics.put(tcp_closes, 1, 0)
      assert {:ok, tcp_stream} = Syslog.stream(tcp_conn, recv_timeout: 500)
      assert_receive {:syslog_peer_ready, _tcp_peer, :tcp}, 5_000
      tcp_worker = tcp_stream.worker
      tcp_tag = tcp_stream.tag
      tcp_mon = monitor_registered(tcp_worker)

      assert %Error{reason: :timeout} = assert_raise(Error, fn -> Enum.to_list(tcp_stream) end)
      assert_receive {:DOWN, ^tcp_mon, :process, ^tcp_worker, :normal}, 5_000
      assert :atomics.get(tcp_closes, 1) == 1
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(tcp_tag)
      refute_received {^tcp_tag, _}

      # 2. Healthy quiet silent-TLS device hitting recv_timeout still finishes terminate/2
      #    gracefully (50 ms TLS close cap completes inside the bounded stop timeout).
      tls_closes = :atomics.new(1, signed: false)

      {:ok, tls_conn} =
        open_session("UDID-SYSLOG-31",
          endpoint: {ep_tls, tls_closes},
          transport: CloseCountTransport
        )

      on_exit(fn -> Lockdown.close(tls_conn) end)

      :atomics.put(tls_closes, 1, 0)
      assert {:ok, tls_stream} = Syslog.stream(tls_conn, recv_timeout: 500)
      assert_receive {:silent_tls_peer_ready, tls_peer}, 5_000
      tls_worker = tls_stream.worker
      tls_tag = tls_stream.tag
      tls_mon = monitor_registered(tls_worker)

      assert %Error{reason: :timeout} = assert_raise(Error, fn -> Enum.to_list(tls_stream) end)
      assert_receive {:DOWN, ^tls_mon, :process, ^tls_worker, :normal}, 5_000
      assert :atomics.get(tls_closes, 1) == 1
      Sync.assert_no_syslog_workers(tls_tag)
      refute_received {^tls_tag, _}
      send(tls_peer, :release)
    end

    test "drains buffered entries before raising a worker-returned :timeout error from setopts/2",
         %{tls: tls} do
      dev_cfg = %{id: 32, udid: "UDID-SYSLOG-32", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SYSLOG-32" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            enable_session_ssl?: false,
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_023,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      {:ok, ctrl} = Agent.start_link(fn -> :pass end)
      on_exit(fn -> if Process.alive?(ctrl), do: Agent.stop(ctrl) end)

      {:ok, conn} =
        open_session("UDID-SYSLOG-32", endpoint: {ep, ctrl}, transport: StallArmTransport)

      on_exit(fn -> Lockdown.close(conn) end)

      counter = :atomics.new(1, signed: false)
      expected_err = Error.new(:timeout, :rearm_timeout)
      Agent.update(ctrl, fn _ -> {:error_after, 1, counter, expected_err} end)

      assert {:ok, stream} = Syslog.stream(conn, recv_timeout: 5_000)
      assert_receive {:syslog_peer_ready, peer, :tcp}, 5_000
      worker = stream.worker
      tag = stream.tag
      worker_mon = monitor_registered(worker)

      # Queue 33 entries (one more than the 32-entry credit batch) while the
      # worker is still passive so the first arm drains the whole chunk in one
      # read; granting the second batch delivers entry 33 and then fails rearming.
      entries = for i <- 1..33, do: "e#{i}"
      payload = Enum.map_join(entries, &(&1 <> <<0>>))
      ref = make_ref()
      send(peer, {:send_sync, payload, ref})
      assert_receive {:syslog_peer_sent, ^ref}, 5_000

      {:ok, collected} = Agent.start_link(fn -> [] end)

      err =
        assert_raise Error, fn ->
          Enum.each(stream, fn entry ->
            Agent.update(collected, &[entry | &1])
          end)
        end

      assert err == expected_err
      assert Enum.reverse(Agent.get(collected, & &1)) == entries
      Agent.stop(collected)

      assert :atomics.get(counter, 1) == 2
      assert_receive {:DOWN, ^worker_mon, :process, ^worker, :normal}, 5_000
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(tag)
      refute_received {^tag, _}
    end

    test "recv_timeout: 0 stops a healthy worker gracefully via terminate/2 without issuing setopts (TCP, silent TLS, closed, and stalling transport)",
         %{tls: tls} do
      dev_cfg = %{id: 33, udid: "UDID-SYSLOG-33", connection_type: "USB"}
      test_pid = self()

      silent_tls_handler = fn :ssl, _sock ->
        send(test_pid, {:silent_tls_peer_ready, self()})

        receive do
          :release -> :ok
        after
          5_000 -> :ok
        end
      end

      {_mock_tcp, ep_tcp} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SYSLOG-33" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            enable_session_ssl?: false,
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_024,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      {_mock_tls, ep_tls} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SYSLOG-33" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_025,
                ssl?: true,
                handler: silent_tls_handler
              }
            }
          }
        )

      # 1. Healthy quiet TCP device with recv_timeout: 0 raises :timeout and runs terminate/2.
      tcp_closes = :atomics.new(1, signed: false)

      {:ok, tcp_conn} =
        open_session("UDID-SYSLOG-33",
          endpoint: {ep_tcp, tcp_closes},
          transport: CloseCountTransport
        )

      on_exit(fn -> Lockdown.close(tcp_conn) end)

      :atomics.put(tcp_closes, 1, 0)
      assert {:ok, tcp_stream} = Syslog.stream(tcp_conn, recv_timeout: 0)
      assert_receive {:syslog_peer_ready, _tcp_peer, :tcp}, 5_000
      tcp_worker = tcp_stream.worker
      tcp_tag = tcp_stream.tag
      tcp_mon = monitor_registered(tcp_worker)

      assert %Error{reason: :timeout} = assert_raise(Error, fn -> Enum.to_list(tcp_stream) end)
      assert_receive {:DOWN, ^tcp_mon, :process, ^tcp_worker, :normal}, 5_000
      assert :atomics.get(tcp_closes, 1) == 1
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(tcp_tag)
      refute_received {^tcp_tag, _}

      # 2. Already-closed stream with recv_timeout: 0 returns [] cleanly (EOF, not :timeout).
      assert {:ok, closed_stream} = Syslog.stream(tcp_conn, recv_timeout: 0)
      assert_receive {:syslog_peer_ready, _closed_peer, :tcp}, 5_000
      closed_tag = closed_stream.tag
      assert :ok == Syslog.close(closed_stream)
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      assert Enum.to_list(closed_stream) == []
      Sync.assert_no_syslog_workers(closed_tag)
      refute_received {^closed_tag, _}

      # 3. Healthy quiet silent-TLS device with recv_timeout: 0 still finishes terminate/2
      #    gracefully (50 ms TLS close cap completes cleanly, worker exits :normal).
      tls_closes = :atomics.new(1, signed: false)

      {:ok, tls_conn} =
        open_session("UDID-SYSLOG-33",
          endpoint: {ep_tls, tls_closes},
          transport: CloseCountTransport
        )

      on_exit(fn -> Lockdown.close(tls_conn) end)

      :atomics.put(tls_closes, 1, 0)
      assert {:ok, tls_stream} = Syslog.stream(tls_conn, recv_timeout: 0)
      assert_receive {:silent_tls_peer_ready, tls_peer}, 5_000
      tls_worker = tls_stream.worker
      tls_tag = tls_stream.tag
      tls_mon = monitor_registered(tls_worker)

      assert %Error{reason: :timeout} = assert_raise(Error, fn -> Enum.to_list(tls_stream) end)
      assert_receive {:DOWN, ^tls_mon, :process, ^tls_worker, :normal}, 5_000
      assert :atomics.get(tls_closes, 1) == 1
      Sync.assert_no_syslog_workers(tls_tag)
      refute_received {^tls_tag, _}
      send(tls_peer, :release)

      # 4. recv_timeout: 0 skips grant_credit rather than issuing a 0 ms GenServer.call
      #    that would arm a stalling transport or race the worker.
      {:ok, ctrl} = Agent.start_link(fn -> :pass end)
      on_exit(fn -> if Process.alive?(ctrl), do: Agent.stop(ctrl) end)

      {:ok, stall_conn} =
        open_session("UDID-SYSLOG-33", endpoint: {ep_tcp, ctrl}, transport: StallArmTransport)

      on_exit(fn -> Lockdown.close(stall_conn) end)

      Agent.update(ctrl, fn _ -> {:stall, test_pid} end)
      assert {:ok, stall_stream} = Syslog.stream(stall_conn, recv_timeout: 0)
      assert_receive {:syslog_peer_ready, _stall_peer, :tcp}, 5_000
      stall_worker = stall_stream.worker
      stall_tag = stall_stream.tag
      stall_mon = monitor_registered(stall_worker)

      assert %Error{reason: :timeout} = assert_raise(Error, fn -> Enum.to_list(stall_stream) end)
      assert_receive {:DOWN, ^stall_mon, :process, ^stall_worker, :normal}, 5_000
      refute_received {:stalled_worker, ^stall_worker}
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(stall_tag)
      refute_received {^stall_tag, _}
    end

    test "recv_timeout: 0 yields already-queued mailbox entries, handles refill boundary and EOF, and stops gracefully",
         %{tls: tls} do
      dev_cfg = %{id: 34, udid: "UDID-SYSLOG-34", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SYSLOG-34" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            enable_session_ssl?: false,
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_026,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      closes = :atomics.new(1, signed: false)

      {:ok, conn} =
        open_session("UDID-SYSLOG-34",
          endpoint: {ep, closes},
          transport: CloseCountTransport
        )

      on_exit(fn -> Lockdown.close(conn) end)

      # 1. Already-delivered entries in the mailbox are yielded on Enum.take/2, and
      #    cleanup stops the worker gracefully and flushes remaining mailbox notices.
      :atomics.put(closes, 1, 0)
      assert {:ok, stream1} = Syslog.stream(conn, recv_timeout: 0)
      assert_receive {:syslog_peer_ready, peer1, :tcp}, 5_000
      worker1 = stream1.worker
      tag1 = stream1.tag
      mon1 = monitor_registered(worker1)

      assert :ok == Syslog.setopts(worker1, active: 2)
      send(peer1, {:send, <<"first", 0, "second", 0, "third", 0>>})

      Sync.wait_until(fn ->
        {:messages, msgs} = Process.info(self(), :messages)
        {tag1, :passive} in msgs
      end)

      assert Enum.take(stream1, 2) == ["first", "second"]
      assert_receive {:DOWN, ^mon1, :process, ^worker1, :normal}, 5_000
      assert :atomics.get(closes, 1) == 1
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(tag1)
      refute_received {^tag1, _}

      # 2. Refill boundary (:passive reached with recv_timeout: 0): yields all
      #    already-delivered entries, then raises :timeout without requesting new
      #    credit and stops the healthy worker gracefully via terminate/2.
      :atomics.put(closes, 1, 0)
      assert {:ok, stream2} = Syslog.stream(conn, recv_timeout: 0)
      assert_receive {:syslog_peer_ready, peer2, :tcp}, 5_000
      worker2 = stream2.worker
      tag2 = stream2.tag
      mon2 = monitor_registered(worker2)

      assert :ok == Syslog.setopts(worker2, active: 2)
      send(peer2, {:send, <<"a", 0, "b", 0, "c", 0>>})

      Sync.wait_until(fn ->
        {:messages, msgs} = Process.info(self(), :messages)
        {tag2, :passive} in msgs
      end)

      err2 =
        assert_raise Error, fn ->
          Enum.each(stream2, fn entry -> send(test_pid, {:yielded_zero, entry}) end)
        end

      assert %Error{reason: :timeout} = err2
      assert_received {:yielded_zero, "a"}
      assert_received {:yielded_zero, "b"}
      refute_received {:yielded_zero, "c"}
      assert_receive {:DOWN, ^mon2, :process, ^worker2, :normal}, 5_000
      assert :atomics.get(closes, 1) == 1
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(tag2)
      refute_received {^tag2, _}

      # 3. Already-delivered entries followed by peer EOF ({tag, :closed}) complete
      #    cleanly without raising :timeout.
      :atomics.put(closes, 1, 0)
      assert {:ok, stream3} = Syslog.stream(conn, recv_timeout: 0)
      assert_receive {:syslog_peer_ready, peer3, :tcp}, 5_000
      worker3 = stream3.worker
      tag3 = stream3.tag
      mon3 = monitor_registered(worker3)

      assert :ok == Syslog.setopts(worker3, active: 2)
      send(peer3, {:send, <<"eof-1", 0>>})
      send(peer3, :close)

      Sync.wait_until(fn ->
        {:messages, msgs} = Process.info(self(), :messages)
        {tag3, :closed} in msgs
      end)

      assert Enum.to_list(stream3) == ["eof-1"]
      assert_receive {:DOWN, ^mon3, :process, ^worker3, :normal}, 5_000
      assert :atomics.get(closes, 1) == 1
      Sync.assert_no_syslog_workers(tag3)
      refute_received {^tag3, _}

      # 4. Killed worker mid-enumeration with recv_timeout: 0 surfaces :killed
      #    (draining the in-flight :DOWN via the dead-worker branch) rather than
      #    raising a spurious :timeout.
      assert {:ok, stream4} = Syslog.stream(conn, recv_timeout: 0)
      assert_receive {:syslog_peer_ready, peer4, :tcp}, 5_000
      worker4 = stream4.worker
      tag4 = stream4.tag

      assert :ok == Syslog.setopts(worker4, active: 2)
      send(peer4, {:send, <<"before-crash", 0>>})

      Sync.wait_until(fn ->
        {:messages, msgs} = Process.info(self(), :messages)
        {tag4, {:syslog, "before-crash"}} in msgs
      end)

      assert {:suspended, ["before-crash"], cont4} =
               Enumerable.reduce(stream4, {:cont, []}, fn entry, acc ->
                 {:suspend, [entry | acc]}
               end)

      Process.exit(worker4, :kill)
      Sync.wait_until(fn -> not Process.alive?(worker4) end)

      err4 = assert_raise Error, fn -> cont4.({:cont, []}) end
      assert %Error{reason: :transport_error, detail: :killed} = err4
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(tag4)
      refute_received {^tag4, _}
    end

    test "short positive recv_timeout timing out during credit grant still stops a responsive worker gracefully",
         %{tls: tls} do
      dev_cfg = %{id: 35, udid: "UDID-SYSLOG-35", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SYSLOG-35" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            enable_session_ssl?: false,
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_027,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      {:ok, ctrl} = Agent.start_link(fn -> :pass end)
      on_exit(fn -> if Process.alive?(ctrl), do: Agent.stop(ctrl) end)

      {:ok, conn} =
        open_session("UDID-SYSLOG-35", endpoint: {ep, ctrl}, transport: StallArmTransport)

      on_exit(fn -> Lockdown.close(conn) end)

      # Pause setopts/2 long enough for grant_credit's short recv_timeout to
      # expire, then resume once close/1 queues the graceful GenServer.stop
      # system message so the healthy worker completes terminate/2 cleanly.
      unblocker =
        Task.async(fn ->
          receive do
            {:setopts_paused, worker, pause_ref} ->
              Sync.wait_until(fn ->
                case Process.info(worker, :messages) do
                  {:messages, msgs} ->
                    Enum.any?(msgs, &match?({:system, _, {:terminate, :normal}}, &1))

                  nil ->
                    true
                end
              end)

              send(worker, {:resume_setopts, pause_ref})
              :resumed
          after
            5_000 -> :timed_out
          end
        end)

      Agent.update(ctrl, fn _ -> {:pause_setopts, unblocker.pid} end)
      assert {:ok, stream} = Syslog.stream(conn, recv_timeout: 20)
      assert_receive {:syslog_peer_ready, _peer, :tcp}, 5_000
      worker = stream.worker
      tag = stream.tag
      worker_mon = monitor_registered(worker)

      assert %Error{reason: :timeout} = assert_raise(Error, fn -> Enum.to_list(stream) end)
      assert Task.await(unblocker, 5_000) == :resumed
      assert_receive {:DOWN, ^worker_mon, :process, ^worker, :normal}, 5_000
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(tag)
      refute_received {^tag, _}
    end

    test "bounds EOF cleanup and kills worker when transport.close/1 stalls, while healthy EOF exits normally",
         %{tls: tls} do
      dev_cfg = %{id: 36, udid: "UDID-SYSLOG-36", connection_type: "USB"}
      test_pid = self()

      {_mock, ep} =
        start_mock(
          devices: [dev_cfg],
          pair_records: %{"UDID-SYSLOG-36" => tls.pair_record_map},
          server_ssl_opts: tls.server_ssl_opts,
          lockdown: %{
            enable_session_ssl?: false,
            services: %{
              "com.apple.syslog_relay" => %{
                port: 53_028,
                ssl?: false,
                handler: interactive_syslog_handler(test_pid)
              }
            }
          }
        )

      {:ok, ctrl} = Agent.start_link(fn -> :pass end)
      on_exit(fn -> if Process.alive?(ctrl), do: Agent.stop(ctrl) end)

      {:ok, conn} =
        open_session("UDID-SYSLOG-36", endpoint: {ep, ctrl}, transport: StallArmTransport)

      on_exit(fn -> Lockdown.close(conn) end)

      # 1. Peer sends entries then closes (EOF) while transport.close/1 stalls:
      #    stream yields all entries, halts promptly well below 5 s, kills the
      #    stalled worker, and leaves no stray workers or messages behind.
      Agent.update(ctrl, fn _ -> {:stall_close, test_pid} end)
      assert {:ok, stream1} = Syslog.stream(conn)
      assert_receive {:syslog_peer_ready, peer1, :tcp}, 5_000
      worker1 = stream1.worker
      tag1 = stream1.tag
      mon1 = monitor_registered(worker1)

      ref1 = make_ref()
      send(peer1, {:send_sync, <<"eof-1", 0, "eof-2", 0>>, ref1})
      assert_receive {:syslog_peer_sent, ^ref1}, 5_000
      send(peer1, :close)

      started1 = System.monotonic_time(:millisecond)
      assert Enum.to_list(stream1) == ["eof-1", "eof-2"]
      elapsed1 = System.monotonic_time(:millisecond) - started1

      assert elapsed1 < 2_000
      assert_received {:stalled_close, ^worker1}
      refute Process.alive?(worker1)
      assert_receive {:DOWN, ^mon1, :process, ^worker1, :killed}, 5_000
      refute_received {:DOWN, _, :process, ^worker1, _}
      Sync.assert_no_syslog_workers(tag1)
      refute_received {^tag1, _}

      # 2. Immediate EOF (no entries) while transport.close/1 stalls also bounds
      #    cleanup and kills the stalled worker.
      assert {:ok, stream2} = Syslog.stream(conn)
      assert_receive {:syslog_peer_ready, peer2, :tcp}, 5_000
      worker2 = stream2.worker
      tag2 = stream2.tag
      mon2 = monitor_registered(worker2)

      send(peer2, :close)

      started2 = System.monotonic_time(:millisecond)
      assert Enum.to_list(stream2) == []
      elapsed2 = System.monotonic_time(:millisecond) - started2

      assert elapsed2 < 2_000
      assert_received {:stalled_close, ^worker2}
      refute Process.alive?(worker2)
      assert_receive {:DOWN, ^mon2, :process, ^worker2, :killed}, 5_000
      refute_received {:DOWN, _, :process, ^worker2, _}
      Sync.assert_no_syslog_workers(tag2)
      refute_received {^tag2, _}

      # 3. Healthy EOF where transport.close/1 finishes after {tag, :closed} has
      #    been consumed (still within the bounded stop timeout) lets the worker
      #    exit :normal without killing it.
      unblocker =
        Task.async(fn ->
          receive do
            {:watch_tag, watch_tag} ->
              receive do
                {:close_paused, worker, pause_ref} ->
                  Sync.wait_until(fn ->
                    {:messages, msgs} = Process.info(test_pid, :messages)
                    {:status, status} = Process.info(test_pid, :status)
                    status == :waiting and {watch_tag, :closed} not in msgs
                  end)

                  send(worker, {:resume_close, pause_ref})
                  :resumed
              after
                5_000 -> :timed_out
              end
          after
            5_000 -> :timed_out
          end
        end)

      Agent.update(ctrl, fn _ -> {:pause_close, unblocker.pid} end)
      assert {:ok, stream3} = Syslog.stream(conn)
      assert_receive {:syslog_peer_ready, peer3, :tcp}, 5_000
      worker3 = stream3.worker
      tag3 = stream3.tag
      mon3 = monitor_registered(worker3)
      send(unblocker.pid, {:watch_tag, tag3})

      ref3 = make_ref()
      send(peer3, {:send_sync, <<"healthy-eof", 0>>, ref3})
      assert_receive {:syslog_peer_sent, ^ref3}, 5_000
      send(peer3, :close)

      assert Enum.to_list(stream3) == ["healthy-eof"]
      assert Task.await(unblocker, 5_000) == :resumed
      assert_receive {:DOWN, ^mon3, :process, ^worker3, :normal}, 5_000
      refute_received {:DOWN, _, :process, ^worker3, _}
      Sync.assert_no_syslog_workers(tag3)
      refute_received {^tag3, _}
    end
  end

  describe "open/3, setopts/3, and stop/2 supervised push" do
    test "starts an unlinked :temporary Server.Syslog worker under Cordial.Syslog.Supervisor",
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

      # Cordial.Application supervises Cordial.Syslog.Supervisor (not Cordial.WorkerSupervisor).
      sup_pid = Process.whereis(Cordial.Syslog.Supervisor)
      assert is_pid(sup_pid)
      assert Process.whereis(Cordial.WorkerSupervisor) == nil

      assert Enum.any?(Supervisor.which_children(Cordial.Supervisor), fn
               {_id, ^sup_pid, :supervisor, [DynamicSupervisor]} -> true
               _ -> false
             end)

      # 1. Internal supervisor (Cordial.Syslog.Supervisor), TLS service, active: :once
      tag1 = make_ref()
      assert {:ok, pid1} = Syslog.open("UDID-PUSH-20", tag1, endpoint: ep)
      assert_receive {:syslog_peer_ready, peer1, :ssl}, 5_000

      {:links, links} = Process.info(self(), :links)
      refute pid1 in links

      assert Enum.any?(DynamicSupervisor.which_children(Cordial.Syslog.Supervisor), fn
               {_id, ^pid1, :worker, [Cordial.Server.Syslog]} -> true
               _ -> false
             end)

      assert pid1 in Sync.syslog_workers(tag1)

      send(peer1, {:send, <<"hello-tls", 0>>})
      assert_receive {^tag1, {:syslog, "hello-tls"}}, 5_000

      mon1 = Process.monitor(pid1)
      assert :ok == Syslog.stop(pid1)
      assert_receive {^tag1, :closed}, 5_000
      assert_receive {:syslog_peer_closed, :ssl}, 5_000
      assert_receive {:DOWN, ^mon1, :process, ^pid1, :normal}, 5_000
      Sync.assert_no_syslog_workers(tag1)
      # Idempotent stop
      assert :ok == Syslog.stop(pid1)
      assert {:error, %Error{reason: :closed}} = Syslog.setopts(pid1, active: :once)

      # 2. Registered local name + reused Lockdown session
      worker_name = :"cordial_syslog_#{System.unique_integer([:positive])}"

      {:ok, conn} = open_session("UDID-PUSH-20", endpoint: ep)
      on_exit(fn -> Lockdown.close(conn) end)

      tag2 = make_ref()

      assert {:ok, pid2} =
               Syslog.open(conn, tag2, name: worker_name, active: true)

      assert_receive {:syslog_peer_ready, peer2, :ssl}, 5_000
      assert pid2 in Sync.syslog_workers(tag2)

      send(peer2, {:send, <<"named-1", 0, "named-2", 0>>})
      assert_receive {^tag2, {:syslog, "named-1"}}, 5_000
      assert_receive {^tag2, {:syslog, "named-2"}}, 5_000

      assert :ok == Syslog.stop(worker_name)
      assert_receive {^tag2, :closed}, 5_000
      assert_receive {:syslog_peer_closed, :ssl}, 5_000
      Sync.assert_no_syslog_workers(tag2)

      # 3. Global atom-named worker stops cleanly on standalone nodes
      global_name = {:global, :"cordial_global_syslog_#{System.unique_integer([:positive])}"}
      tag3 = make_ref()

      assert {:ok, pid3} =
               Syslog.open(conn, tag3, name: global_name, active: false)

      assert_receive {:syslog_peer_ready, _peer3, :ssl}, 5_000
      assert pid3 in Sync.syslog_workers(tag3)
      mon3 = Process.monitor(pid3)

      assert :ok == Syslog.stop(global_name)
      assert_receive {^tag3, :closed}, 5_000
      assert_receive {:syslog_peer_closed, :ssl}, 5_000
      assert_receive {:DOWN, ^mon3, :process, ^pid3, :normal}, 5_000
      Sync.assert_no_syslog_workers(tag3)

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

      tag = make_ref()

      # Start with active: 2
      assert {:ok, worker} =
               Syslog.open("UDID-PUSH-21", tag,
                 endpoint: ep,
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
      Sync.assert_no_syslog_workers(tag)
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
                 into: consumer,
                 active: :once
               )

      assert_receive {:syslog_peer_ready, peer, :tcp}, 5_000
      assert worker in Sync.syslog_workers(tag)
      worker_mon = monitor_registered(worker)

      send(peer, {:send, <<"for-consumer", 0>>})
      assert_receive {:consumer_got, "for-consumer"}, 5_000
      refute_receive {^tag, _}, 50

      # Crash the consumer -> worker closes device socket and exits :normal without restarting
      send(consumer, :crash)

      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      assert_receive {:DOWN, ^worker_mon, :process, ^worker, :normal}, 5_000
      Sync.assert_no_syslog_workers(tag)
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

      {dead_consumer, dead_mon} = spawn_monitor(fn -> :ok end)
      assert_receive {:DOWN, ^dead_mon, :process, ^dead_consumer, :normal}, 5_000
      dead_tag = make_ref()

      assert {:error, %Error{}} =
               Syslog.open("UDID-PUSH-23", dead_tag,
                 endpoint: ep,
                 into: dead_consumer
               )

      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(dead_tag)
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

      # 1. Peer closes stream cleanly
      tag1 = make_ref()

      assert {:ok, w1} =
               Syslog.open("UDID-PUSH-24", tag1,
                 endpoint: ep,
                 active: :once
               )

      assert_receive {:syslog_peer_ready, peer1, :tcp}, 5_000
      assert w1 in Sync.syslog_workers(tag1)
      mon1 = monitor_registered(w1)

      send(peer1, :close)
      assert_receive {^tag1, :closed}, 5_000
      assert_receive {:DOWN, ^mon1, :process, ^w1, :normal}, 5_000
      Sync.assert_no_syslog_workers(tag1)

      # 2. Framing error (oversized entry) delivers error, closes socket, does not crash caller
      tag2 = make_ref()

      assert {:ok, w2} =
               Syslog.open("UDID-PUSH-24", tag2,
                 endpoint: ep,
                 active: :once,
                 max_frame_size: 4
               )

      assert_receive {:syslog_peer_ready, peer2, :tcp}, 5_000
      assert w2 in Sync.syslog_workers(tag2)
      mon2 = monitor_registered(w2)

      send(peer2, {:send, <<"12345", 0>>})

      assert_receive {^tag2, {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}}},
                     5_000

      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      assert_receive {:DOWN, ^mon2, :process, ^w2, :normal}, 5_000
      refute_receive {^tag2, :closed}, 50
      Sync.assert_no_syslog_workers(tag2)

      # 3. Framing error after more valid entries than credit preserves all valid entries across setopts
      tag3 = make_ref()

      assert {:ok, w3} =
               Syslog.open("UDID-PUSH-24", tag3,
                 endpoint: ep,
                 active: :once,
                 max_frame_size: 4
               )

      assert_receive {:syslog_peer_ready, peer3, :tcp}, 5_000
      mon3 = monitor_registered(w3)

      send(peer3, {:send, <<"ok1", 0, "ok2", 0, "ok3", 0, "12345", 0>>})
      assert_receive {^tag3, {:syslog, "ok1"}}, 5_000
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      refute_receive {^tag3, _}, 50

      assert :ok == Syslog.setopts(w3, active: 1)
      assert_receive {^tag3, {:syslog, "ok2"}}, 5_000
      assert_receive {^tag3, :passive}, 5_000
      refute_receive {^tag3, _}, 50

      assert :ok == Syslog.setopts(w3, active: :once)
      assert_receive {^tag3, {:syslog, "ok3"}}, 5_000

      assert_receive {^tag3, {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}}},
                     5_000

      assert_receive {:DOWN, ^mon3, :process, ^w3, :normal}, 5_000
      refute_receive {^tag3, :closed}, 50
      Sync.assert_no_syslog_workers(tag3)
    end

    test "raises on invalid options and closes channel if worker start fails", %{tls: tls} do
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

      assert_raise ArgumentError, fn -> Syslog.open("UDID-PUSH-25", :t, :bad) end

      for {key, value} <- [into: :not_a_pid, active: -1, max_frame_size: -1] do
        assert_raise ArgumentError, ~r/invalid #{inspect(key)}/, fn ->
          Syslog.open("UDID-PUSH-25", :t, [{:endpoint, ep}, {key, value}])
        end
      end

      # Reused session + unsupported :supervisor or malformed :name -> rejected before StartService
      {:ok, conn} = open_session("UDID-PUSH-25", endpoint: ep)
      on_exit(fn -> Lockdown.close(conn) end)
      MockUsbmuxd.clear_events(mock)

      assert_raise ArgumentError, ~r/invalid :supervisor/, fn ->
        Syslog.open(conn, :t, supervisor: 123)
      end

      assert_raise ArgumentError, ~r/invalid :supervisor/, fn ->
        Syslog.open(conn, :t, supervisor: Cordial.Syslog.Supervisor)
      end

      assert_raise ArgumentError, ~r/invalid :name/, fn -> Syslog.open(conn, :t, name: 123) end

      refute Enum.any?(MockUsbmuxd.events(mock), &match?({:lockdown, "StartService", _, _}, &1))

      # Duplicate :name -> returns :already_started and closes opened syslog channel cleanly
      taken_name = :"cordial_taken_syslog_#{System.unique_integer([:positive])}"
      existing = start_supervised!({Agent, fn -> :ok end}, id: taken_name)
      true = Process.register(existing, taken_name)

      assert {:error, %Error{reason: :already_started, detail: ^existing}} =
               Syslog.open(conn, :dup_tag, name: taken_name)

      assert_receive {:syslog_peer_closed, :tcp}, 5_000

      # Raising {:via, ...} name lookup -> returns redacted error and closes opened channel
      assert {:error, %Error{reason: :transport_error, detail: :child_start_failed}} =
               Syslog.open(conn, :via_tag, name: {:via, RaisingVia, :syslog_worker})

      assert_receive {:syslog_peer_closed, :tcp}, 5_000

      # setopts/stop raise on invalid opts and are safe on dead/remote servers
      assert_raise ArgumentError, fn -> Syslog.setopts(self(), :bad) end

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
        open_session("UDID-PUSH-26", endpoint: {ep, ctrl}, transport: StallArmTransport)

      on_exit(fn -> Lockdown.close(conn) end)

      # Only sockets connected from here on stall when Server.Syslog arms them.
      Agent.update(ctrl, fn _ -> {:stall, test_pid} end)
      stalled_tag = make_ref()

      assert {:error, %Error{reason: :timeout}} =
               Syslog.open(conn, stalled_tag, timeout: 500)

      assert_receive {:stalled_worker, worker_pid}, 5_000
      mon = Process.monitor(worker_pid)
      assert_receive {:DOWN, ^mon, :process, ^worker_pid, _reason}, 5_000
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(stalled_tag)
      refute_receive {^stalled_tag, _}, 50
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
        open_session("UDID-PUSH-28", endpoint: {ep, ctrl}, transport: StallArmTransport)

      on_exit(fn -> Lockdown.close(conn) end)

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
          Syslog.open(conn, tag1, into: consumer, active: :once)
        end)

      assert_receive {:syslog_peer_ready, _peer1, :tcp}, 5_000
      assert_receive {:ownership_transferred, worker1, ^opener1}, 5_000
      worker1_mon = monitor_registered(worker1)

      Process.exit(opener1, :kill)

      assert_receive {:DOWN, ^worker1_mon, :process, ^worker1, :normal}, 5_000
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      refute_receive {:consumer_msg, _}, 50
      Sync.assert_no_syslog_workers(tag1)

      # 1b. Opener is killed while attach/3 is paused in setopts/2: resuming
      #     setopts/2 closes the socket silently and stops :normal without
      #     notifying :into.
      Agent.update(ctrl, fn _ -> {:pause_setopts, test_pid} end)
      tag1b = make_ref()

      {opener1b, opener1b_mon} =
        spawn_monitor(fn ->
          Syslog.open(conn, tag1b, into: consumer, active: :once)
        end)

      assert_receive {:syslog_peer_ready, _peer1b, :tcp}, 5_000
      assert_receive {:setopts_paused, worker1b, pause_ref}, 5_000
      worker1b_mon = monitor_registered(worker1b)

      Process.exit(opener1b, :kill)
      assert_receive {:DOWN, ^opener1b_mon, :process, ^opener1b, :killed}, 5_000

      Sync.wait_until(fn ->
        case Process.info(worker1b, :messages) do
          {:messages, msgs} ->
            Enum.any?(msgs, &match?({:DOWN, _, :process, ^opener1b, :killed}, &1))

          _ ->
            false
        end
      end)

      send(worker1b, {:resume_setopts, pause_ref})

      assert_receive {:DOWN, ^worker1b_mon, :process, ^worker1b, :normal}, 5_000
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      refute_receive {:consumer_msg, _}, 50
      Sync.assert_no_syslog_workers(tag1b)

      # 2. Once attach/3 completes, opener exiting does not stop the worker;
      #    the long-lived :into consumer remains in charge.
      Agent.update(ctrl, fn _ -> :pass end)
      tag2 = make_ref()

      {opener2, opener2_mon} =
        spawn_monitor(fn ->
          {:ok, worker} =
            Syslog.open(conn, tag2, into: consumer, active: :once)

          send(test_pid, {:opened, worker})
        end)

      assert_receive {:syslog_peer_ready, peer2, :tcp}, 5_000
      assert_receive {:opened, worker2}, 5_000
      assert_receive {:DOWN, ^opener2_mon, :process, ^opener2, :normal}, 5_000

      assert Process.alive?(worker2)
      assert worker2 in Sync.syslog_workers(tag2)
      send(peer2, {:send, <<"after-opener-exit", 0>>})
      assert_receive {:consumer_msg, {^tag2, {:syslog, "after-opener-exit"}}}, 5_000

      # Exiting the :into consumer now closes the socket and stops the worker.
      worker2_mon = monitor_registered(worker2)
      send(consumer, :stop)
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      assert_receive {:DOWN, ^worker2_mon, :process, ^worker2, :normal}, 5_000
      Sync.assert_no_syslog_workers(tag2)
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
        open_session("UDID-PUSH-29", endpoint: {ep, ctrl}, transport: StallArmTransport)

      on_exit(fn -> Lockdown.close(conn) end)

      # Positive control: an in-budget open traces one start_child call under
      # Cordial.Syslog.Supervisor.
      ok_tag = make_ref()

      assert {{:ok, worker}, [[Cordial.Syslog.Supervisor, {Cordial.Server.Syslog, _}]]} =
               trace_start_child_calls(fn -> Syslog.open(conn, ok_tag, timeout: 5_000) end)

      assert_receive {:syslog_peer_ready, _ok_peer, :tcp}, 5_000
      assert :ok == Syslog.stop(worker)
      assert_receive {^ok_tag, :closed}, 5_000
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(ok_tag)

      # Let open_service finish opening the service socket, then exhaust the remaining
      # setup budget right before attach_to_worker would start the worker.
      Agent.update(ctrl, fn _ -> {:delay_payload, 600} end)
      expired_tag = make_ref()

      assert {{:error, %Error{reason: :timeout}}, []} =
               trace_start_child_calls(fn -> Syslog.open(conn, expired_tag, timeout: 500) end)

      assert_receive {:syslog_peer_ready, _peer, :tcp}, 5_000
      assert_receive {:syslog_peer_closed, :tcp}, 5_000
      Sync.assert_no_syslog_workers(expired_tag)
    end
  end

  defp trace_start_child_calls(fun) do
    test_pid = self()

    collector =
      Task.async(fn ->
        collect = fn collect, acc ->
          receive do
            {:trace, ^test_pid, :call, {DynamicSupervisor, :start_child, args}} ->
              collect.(collect, [args | acc])

            :stop ->
              Enum.reverse(acc)
          end
        end

        collect.(collect, [])
      end)

    trace = :trace.session_create(:syslog_start_child, collector.pid, [])

    try do
      :trace.function(trace, {DynamicSupervisor, :start_child, 2}, true, [])
      :trace.process(trace, test_pid, true, [:call])

      result =
        try do
          fun.()
        after
          :trace.process(trace, test_pid, false, [:call])
        end

      ref = :trace.delivered(trace, test_pid)
      receive do: ({:trace_delivered, ^test_pid, ^ref} -> :ok)
      :trace.session_destroy(trace)
      send(collector.pid, :stop)
      {result, Task.await(collector, 5_000)}
    catch
      kind, reason ->
        :trace.session_destroy(trace)
        send(collector.pid, :stop)
        _ = Task.await(collector, 5_000)
        :erlang.raise(kind, reason, __STACKTRACE__)
    end
  end
end
