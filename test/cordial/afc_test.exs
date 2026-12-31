defmodule Cordial.AFCTest do
  use ExUnit.Case, async: true

  alias Cordial.{AFC, Channel, Deadline, Error, Lockdown}
  alias Cordial.AFC.FileInfo
  alias Cordial.Test.{FakeTransport, MockUsbmuxd}
  alias Cordial.Wire.{AFCFrame, Buffer, LengthFrame}

  # Transport wrapper for deterministic Deadline expiry and short-read testing.
  defmodule ControlledTransport do
    @behaviour Cordial.Transport

    alias Cordial.Deadline
    alias Cordial.Test.FakeTransport

    @impl true
    def connect(endpoint, timeout), do: FakeTransport.connect(endpoint, timeout)

    @impl true
    def send(sock, payload, timeout) do
      case Process.get(__MODULE__) do
        {:expire_after_send, now_ms} ->
          res = FakeTransport.send(sock, payload, timeout)
          if res == :ok, do: Deadline.put_now(now_ms)
          res

        {:send_error, reason} ->
          {:error, reason}

        _other ->
          FakeTransport.send(sock, payload, timeout)
      end
    end

    @impl true
    def recv(sock, length, timeout) do
      do_recv(Process.get(__MODULE__), sock, length, timeout)
    end

    defp do_recv({:short_read, bytes}, _sock, length, _timeout) when length > 0, do: {:ok, bytes}

    defp do_recv({:expire_after_body_recv, now_ms}, sock, length, timeout)
         when length != 40 and length > 0 do
      res = FakeTransport.recv(sock, length, timeout)
      if match?({:ok, _}, res), do: Deadline.put_now(now_ms)
      res
    end

    defp do_recv({:expire_on_probe, target_probe, now_ms}, sock, 0, 0) do
      count = (Process.get({__MODULE__, :probe_count}) || 0) + 1
      Process.put({__MODULE__, :probe_count}, count)
      if count == target_probe, do: Deadline.put_now(now_ms)
      FakeTransport.recv(sock, 0, 0)
    end

    defp do_recv(:raise_on_recv, _sock, _length, _timeout), do: raise("recv exploded")
    defp do_recv(_mode, sock, length, timeout), do: FakeTransport.recv(sock, length, timeout)

    @impl true
    defdelegate setopts(sock, opts), to: FakeTransport
    @impl true
    defdelegate controlling_process(sock, pid), to: FakeTransport
    @impl true
    defdelegate upgrade_tls(sock, creds, timeout), to: FakeTransport
    @impl true
    defdelegate close(sock), to: FakeTransport
    @impl true
    defdelegate handle_msg(msg, sock), to: FakeTransport
  end

  setup_all do
    {:ok, tls: MockUsbmuxd.tls_materials()}
  end

  # ---------------------------------------------------------------------------
  # Scripted FakeTransport AFC peer helpers
  # ---------------------------------------------------------------------------

  defp scripted_afc(script, opts \\ []) do
    transport = Keyword.get(opts, :transport, FakeTransport)
    afc_opts = Keyword.drop(opts, [:transport])
    endpoint = start_supervised!({FakeTransport, notify: self()}, id: make_ref())
    test_pid = self()

    spawn_link(fn ->
      :ok = FakeTransport.attach_peer(endpoint)
      play_afc(endpoint, test_pid, Buffer.new(:afc), script)
    end)

    {:ok, sock} = transport.connect(endpoint, 5_000)
    assert_received {:fake_transport_connected, id}
    channel = Channel.new(transport, sock, false)
    afc = AFC.from_channel(channel, afc_opts)
    on_exit(fn -> AFC.close(afc) end)

    %{afc: afc, channel: channel, endpoint: endpoint, id: id}
  end

  defp play_afc(_endpoint, _test_pid, _buf, []), do: Process.sleep(:infinity)

  defp play_afc(endpoint, test_pid, buf, [step | rest]) do
    case recv_next_afc_frame(endpoint, buf) do
      {:ok, frame, next_buf} ->
        send(test_pid, {:afc_request, frame})
        apply_step(endpoint, frame, step)
        play_afc(endpoint, test_pid, next_buf, rest)

      {:error, _reason} ->
        :ok
    end
  end

  defp recv_next_afc_frame(endpoint, buf) do
    case FakeTransport.peer_recv(endpoint, :infinity) do
      {:ok, chunk} ->
        case Buffer.feed(buf, chunk) do
          {:ok, [frame], next_buf} -> {:ok, frame, next_buf}
          {:ok, [], next_buf} -> recv_next_afc_frame(endpoint, next_buf)
          {:error, _frames, err} -> {:error, err}
        end

      {:error, _} = err ->
        err
    end
  end

  defp apply_step(endpoint, req, fun) when is_function(fun, 1) do
    apply_step(endpoint, req, fun.(req))
  end

  defp apply_step(endpoint, req, {:data, payload}) do
    {:ok, wire} = AFCFrame.encode_raw(AFCFrame.op_data(), req.packet_num, <<>>, payload)
    _ = FakeTransport.peer_send(endpoint, wire)
    :ok
  end

  defp apply_step(endpoint, req, {:status, code}) do
    {:ok, wire} =
      AFCFrame.encode_raw(
        AFCFrame.op_status(),
        req.packet_num,
        <<code::unsigned-little-64>>,
        <<>>
      )

    :ok = FakeTransport.peer_send(endpoint, wire)
  end

  defp apply_step(endpoint, req, {:open_res, handle}) do
    {:ok, wire} =
      AFCFrame.encode_raw(
        AFCFrame.op_file_open_res(),
        req.packet_num,
        <<handle::unsigned-little-64>>,
        <<>>
      )

    :ok = FakeTransport.peer_send(endpoint, wire)
  end

  defp apply_step(endpoint, _req, {:raw, bytes}) do
    :ok = FakeTransport.peer_send(endpoint, bytes)
  end

  defp apply_step(endpoint, _req, {:raw_and_close, bytes}) do
    :ok = FakeTransport.peer_send(endpoint, bytes)
    :ok = FakeTransport.peer_close(endpoint)
  end

  defp apply_step(endpoint, _req, {:chunks, chunks}) do
    Enum.each(chunks, fn chunk ->
      :ok = FakeTransport.peer_send(endpoint, chunk)
    end)
  end

  defp apply_step(endpoint, _req, :close), do: :ok = FakeTransport.peer_close(endpoint)
  defp apply_step(_endpoint, _req, :silent), do: :ok

  # ---------------------------------------------------------------------------
  # MockUsbmuxd in-memory AFC handler
  # ---------------------------------------------------------------------------

  defp start_mock_afc(opts) do
    tls = Keyword.fetch!(opts, :tls)
    service = Keyword.get(opts, :service, "com.apple.afc")
    ssl? = Keyword.get(opts, :ssl?, true)
    port = Keyword.get(opts, :port, 55_100)
    fs = Keyword.get(opts, :fs, default_fs())
    house_arrest? = Keyword.get(opts, :house_arrest?, false)
    test_pid = self()

    handler = fn mode, sock ->
      run_mock_afc_handler(mode, sock, fs, house_arrest?, test_pid)
    end

    {:ok, mock} =
      MockUsbmuxd.start_link(
        devices: [%{id: 1, udid: "UDID-AFC-1", connection_type: "USB"}],
        pair_records: %{"UDID-AFC-1" => tls.pair_record_map},
        server_ssl_opts: tls.server_ssl_opts,
        lockdown: %{
          services: %{
            service => %{port: port, ssl?: ssl?, handler: handler}
          }
        }
      )

    on_exit(fn -> MockUsbmuxd.stop(mock) end)
    {mock, MockUsbmuxd.endpoint(mock)}
  end

  defp run_mock_afc_handler(mode, sock, fs, true, test_pid) do
    with {:ok, <<len::unsigned-big-32>>} <- recv_sock(mode, sock, 4),
         {:ok, body} <- recv_sock(mode, sock, len),
         {:ok, req} <- LengthFrame.decode_raw_plist(body) do
      send(test_pid, {:house_arrest_request, req})
      {:ok, reply} = LengthFrame.encode_plist(%{"Status" => "Complete"})
      :ok = send_sock(mode, sock, reply)
      serve_afc_socket(mode, sock, fs, %{next_handle: 1, handles: %{}}, test_pid)
    end
  end

  defp run_mock_afc_handler(mode, sock, fs, false, test_pid) do
    serve_afc_socket(mode, sock, fs, %{next_handle: 1, handles: %{}}, test_pid)
  end

  defp default_fs do
    %{
      dirs: %{"/" => [".", "..", "DCIM", "hello.txt"]},
      info: %{
        "/DCIM" => %{"st_ifmt" => "S_IFDIR", "st_size" => "64", "st_nlink" => "2"},
        "/hello.txt" => %{
          "st_ifmt" => "S_IFREG",
          "st_size" => "11",
          "st_blocks" => "8",
          "st_nlink" => "1",
          "st_mtime" => "1700000000000000000",
          "st_birthtime" => "1699999999000000000"
        }
      },
      files: %{"/hello.txt" => "hello world"}
    }
  end

  defp serve_afc_socket(mode, sock, fs, state, test_pid) do
    with {:ok, hdr_bytes} <- recv_sock(mode, sock, AFCFrame.header_size()),
         {:ok, header} <- AFCFrame.decode_header(hdr_bytes),
         {:ok, body} <- recv_sock(mode, sock, header.entire_length - AFCFrame.header_size()),
         {:ok, req} <- AFCFrame.decode_body(header, body) do
      send(test_pid, {:mock_afc_op, req.operation, req.packet_num})
      {reply_wire, next_state} = handle_mock_afc(req, fs, state)
      :ok = send_sock(mode, sock, reply_wire)
      serve_afc_socket(mode, sock, fs, next_state, test_pid)
    else
      _ -> :ok
    end
  end

  defp handle_mock_afc(
         %AFCFrame{operation: 0x03, packet_num: pkt, header_payload: path_z},
         fs,
         state
       ) do
    path = String.trim_trailing(path_z, <<0>>)

    case Map.fetch(fs.dirs, path) do
      {:ok, entries} ->
        payload = Enum.map_join(entries, "", &(&1 <> <<0>>))
        {:ok, wire} = AFCFrame.encode_raw(AFCFrame.op_data(), pkt, <<>>, payload)
        {wire, state}

      :error ->
        {:ok, wire} =
          AFCFrame.encode_raw(AFCFrame.op_status(), pkt, <<8::unsigned-little-64>>, <<>>)

        {wire, state}
    end
  end

  defp handle_mock_afc(
         %AFCFrame{operation: 0x0A, packet_num: pkt, header_payload: path_z},
         fs,
         state
       ) do
    path = String.trim_trailing(path_z, <<0>>)

    case Map.fetch(fs.info, path) do
      {:ok, kv} ->
        payload = Enum.map_join(kv, "", fn {k, v} -> k <> <<0>> <> v <> <<0>> end)
        {:ok, wire} = AFCFrame.encode_raw(AFCFrame.op_data(), pkt, <<>>, payload)
        {wire, state}

      :error ->
        {:ok, wire} =
          AFCFrame.encode_raw(AFCFrame.op_status(), pkt, <<8::unsigned-little-64>>, <<>>)

        {wire, state}
    end
  end

  defp handle_mock_afc(
         %AFCFrame{
           operation: 0x0D,
           packet_num: pkt,
           header_payload: <<1::unsigned-little-64, path_z::binary>>
         },
         fs,
         state
       ) do
    path = String.trim_trailing(path_z, <<0>>)

    case Map.fetch(fs.files, path) do
      {:ok, content} ->
        handle = state.next_handle

        next_state = %{
          state
          | next_handle: handle + 1,
            handles: Map.put(state.handles, handle, {content, 0})
        }

        {:ok, wire} =
          AFCFrame.encode_raw(
            AFCFrame.op_file_open_res(),
            pkt,
            <<handle::unsigned-little-64>>,
            <<>>
          )

        {wire, next_state}

      :error ->
        {:ok, wire} =
          AFCFrame.encode_raw(AFCFrame.op_status(), pkt, <<8::unsigned-little-64>>, <<>>)

        {wire, state}
    end
  end

  defp handle_mock_afc(
         %AFCFrame{
           operation: 0x0F,
           packet_num: pkt,
           header_payload: <<handle::unsigned-little-64, size::unsigned-little-64>>
         },
         _fs,
         state
       ) do
    case Map.fetch(state.handles, handle) do
      {:ok, {content, offset}} when offset >= byte_size(content) ->
        {:ok, wire} = AFCFrame.encode_raw(AFCFrame.op_data(), pkt, <<>>, <<>>)
        {wire, state}

      {:ok, {content, offset}} ->
        take = min(size, byte_size(content) - offset)
        chunk = binary_part(content, offset, take)
        next_handles = Map.put(state.handles, handle, {content, offset + take})
        {:ok, wire} = AFCFrame.encode_raw(AFCFrame.op_data(), pkt, <<>>, chunk)
        {wire, %{state | handles: next_handles}}

      :error ->
        {:ok, wire} =
          AFCFrame.encode_raw(AFCFrame.op_status(), pkt, <<7::unsigned-little-64>>, <<>>)

        {wire, state}
    end
  end

  defp handle_mock_afc(
         %AFCFrame{
           operation: 0x14,
           packet_num: pkt,
           header_payload: <<handle::unsigned-little-64>>
         },
         _fs,
         state
       ) do
    {:ok, wire} = AFCFrame.encode_raw(AFCFrame.op_status(), pkt, <<0::unsigned-little-64>>, <<>>)
    {wire, %{state | handles: Map.delete(state.handles, handle)}}
  end

  defp recv_sock(_mode, _sock, 0), do: {:ok, <<>>}
  defp recv_sock(:tcp, sock, n), do: :gen_tcp.recv(sock, n, 5_000)
  defp recv_sock(:ssl, sock, n), do: :ssl.recv(sock, n, 5_000)

  defp send_sock(:tcp, sock, data), do: :gen_tcp.send(sock, data)
  defp send_sock(:ssl, sock, data), do: :ssl.send(sock, data)

  # ---------------------------------------------------------------------------
  # Scripted FakeTransport tests
  # ---------------------------------------------------------------------------

  describe "multi-operation session and framing via FakeTransport" do
    test "runs list_dir, stat, with_file/read_chunk, and read_file with monotonic packet_num" do
      %{afc: afc} =
        scripted_afc([
          {:data, ".\0..\0DCIM\0notes.txt\0"},
          {:data,
           "st_ifmt\0S_IFLNK\0st_size\012\0st_blocks\08\0st_nlink\01\0st_mtime\0100\0st_birthtime\050\0LinkTarget\0/target\0"},
          {:open_res, 7},
          {:data, "abc"},
          {:status, 0},
          {:status, 0},
          {:open_res, 8},
          {:data, "hello "},
          {:data, "world"},
          {:data, <<>>},
          {:status, 0}
        ])

      assert inspect(afc) == "#Cordial.AFC<open>"
      assert {:ok, ["DCIM", "notes.txt"]} = AFC.list_dir(afc, "/")

      assert {:ok,
              %FileInfo{
                type: :symlink,
                size: 12,
                blocks: 8,
                nlink: 1,
                mtime_ns: 100,
                birthtime_ns: 50,
                link_target: "/target",
                raw: %{"st_ifmt" => "S_IFLNK", "LinkTarget" => "/target"}
              }} = AFC.stat(afc, "/link")

      assert {:ok, "abc"} =
               AFC.with_file(afc, "/small.txt", fn file ->
                 assert inspect(file) == "#Cordial.AFC.File<handle: 7, mode: :read>"
                 assert {:ok, "abc"} = AFC.read_chunk(file, 16)
                 assert :eof = AFC.read_chunk(file, 16)
                 {:ok, "abc"}
               end)

      assert {:ok, "hello world"} = AFC.read_file(afc, "/hello.txt", chunk_size: 6)

      # Verify strictly monotonic packet_num across all 11 frames
      packet_nums =
        for _ <- 1..11 do
          assert_received {:afc_request, %AFCFrame{packet_num: n}}
          n
        end

      assert packet_nums == Enum.to_list(1..11)

      assert :ok = AFC.close(afc)
      assert :ok = AFC.close(afc)
      assert inspect(afc) == "#Cordial.AFC<closed>"
      assert {:error, %Error{reason: :closed}} = AFC.list_dir(afc, "/")
    end

    test "handles fragmented mid-header and mid-body replies and coalesced header+body" do
      %{afc: afc} =
        scripted_afc([
          fn req ->
            {:ok, wire} = AFCFrame.encode_raw(AFCFrame.op_data(), req.packet_num, <<>>, "a\0b\0")
            # Split across 1-byte chunks (mid-header + mid-body)
            chunks = for <<b::binary-size(1) <- wire>>, do: b
            {:chunks, chunks}
          end,
          fn req ->
            {:ok, wire} =
              AFCFrame.encode_raw(AFCFrame.op_data(), req.packet_num, <<>>, "st_ifmt\0S_IFREG\0")

            {:raw, wire}
          end
        ])

      assert {:ok, ["a", "b"]} = AFC.list_dir(afc, "/")
      assert {:ok, %FileInfo{type: :regular}} = AFC.stat(afc, "/a")
    end

    test "parses all FileInfo st_ifmt types and unknown/missing/non-numeric fields" do
      entries = [
        {"S_IFREG", :regular},
        {"S_IFDIR", :directory},
        {"S_IFLNK", :symlink},
        {"S_IFBLK", :block},
        {"S_IFCHR", :char},
        {"S_IFIFO", :fifo},
        {"S_IFSOCK", :socket},
        {"S_IFCUSTOM", {:unknown, "S_IFCUSTOM"}}
      ]

      script =
        Enum.map(entries, fn {raw_type, _} ->
          {:data, "st_ifmt\0#{raw_type}\0st_size\0bad\0"}
        end) ++ [{:data, "extra\0val\0"}]

      %{afc: afc} = scripted_afc(script)

      for {_raw_type, expected_type} <- entries do
        assert {:ok, %FileInfo{type: ^expected_type, size: nil}} = AFC.stat(afc, "/x")
      end

      assert {:ok, %FileInfo{type: nil, raw: %{"extra" => "val"}}} = AFC.stat(afc, "/y")
    end

    test "recoverable :afc_error leaves channel open and usable" do
      %{afc: afc, id: id} =
        scripted_afc([
          {:status, 8},
          {:status, 10},
          {:status, 99},
          {:data, "recovered\0"}
        ])

      assert {:error, %Error{reason: :afc_error, detail: :object_not_found}} =
               AFC.stat(afc, "/nope")

      assert {:error, %Error{reason: :afc_error, detail: :perm_denied}} =
               AFC.list_dir(afc, "/secret")

      assert {:error, %Error{reason: :afc_error, detail: {:code, 99}}} =
               AFC.read_file(afc, "/weird")

      refute_received {:fake_transport_closed, ^id}
      assert {:ok, ["recovered"]} = AFC.list_dir(afc, "/")
    end
  end

  describe "protocol violations, unsolicited data, disconnects, and timeouts" do
    test "unsolicited coalesced second reply closes channel on next request" do
      %{afc: afc, id: id} =
        scripted_afc([
          fn req ->
            {:ok, r1} = AFCFrame.encode_raw(AFCFrame.op_data(), req.packet_num, <<>>, "ok\0")

            {:ok, extra} =
              AFCFrame.encode_raw(AFCFrame.op_data(), req.packet_num + 1, <<>>, "unsolicited\0")

            {:raw, <<r1::binary, extra::binary>>}
          end
        ])

      assert {:ok, ["ok"]} = AFC.list_dir(afc, "/")

      assert {:error, %Error{reason: :invalid_frame, detail: :unexpected_unsolicited_data}} =
               AFC.list_dir(afc, "/")

      assert_received {:fake_transport_closed, ^id}
      assert {:error, %Error{reason: :closed}} = AFC.list_dir(afc, "/")
    end

    test "bad magic, bad lengths, oversized frame, packet_num mismatch, and OP_DATA header close channel" do
      bad_cases = [
        {:invalid_magic,
         fn _req ->
           {:raw,
            <<"BADMAGIC", 40::unsigned-little-64, 40::unsigned-little-64, 1::unsigned-little-64,
              1::unsigned-little-64>>}
         end},
        {:this_length_too_small,
         fn _req ->
           {:raw,
            <<"CFA6LPAA", 40::unsigned-little-64, 32::unsigned-little-64, 1::unsigned-little-64,
              1::unsigned-little-64>>}
         end},
        {:entire_length_too_small,
         fn _req ->
           {:raw,
            <<"CFA6LPAA", 40::unsigned-little-64, 48::unsigned-little-64, 1::unsigned-little-64,
              1::unsigned-little-64>>}
         end},
        {:frame_too_large,
         fn _req ->
           # Header alone claims 1000 bytes (max_frame_size is 128); body is NEVER sent.
           {:raw,
            <<"CFA6LPAA", 1000::unsigned-little-64, 40::unsigned-little-64, 1::unsigned-little-64,
              2::unsigned-little-64>>}
         end},
        {:unexpected_header_payload,
         fn req ->
           {:ok, wire} = AFCFrame.encode_raw(AFCFrame.op_data(), req.packet_num, "bad", "data")
           {:raw, wire}
         end},
        {{:packet_num_mismatch, 1, 99},
         fn _req ->
           {:ok, wire} = AFCFrame.encode_raw(AFCFrame.op_data(), 99, <<>>, "x\0")
           {:raw, wire}
         end}
      ]

      for {expected_detail, step} <- bad_cases do
        %{afc: afc, id: id} = scripted_afc([step], max_frame_size: 128)

        assert {:error, %Error{reason: :invalid_frame, detail: ^expected_detail}} =
                 AFC.list_dir(afc, "/")

        assert_received {:fake_transport_closed, ^id}
        assert {:error, %Error{reason: :closed}} = AFC.list_dir(afc, "/")
      end
    end

    test "peer disconnect mid-header, mid-body, or before reply closes channel" do
      # Mid-header disconnect
      %{afc: afc1} =
        scripted_afc([
          fn _req ->
            {:raw_and_close, <<"CFA6LPAA", 48::unsigned-little-64>>}
          end
        ])

      assert {:error, %Error{reason: :closed}} = AFC.list_dir(afc1, "/")
      assert inspect(afc1) == "#Cordial.AFC<closed>"
      assert {:error, %Error{reason: :closed}} = AFC.list_dir(afc1, "/")

      # Mid-body disconnect
      %{afc: afc2} =
        scripted_afc([
          fn req ->
            {:ok, wire} = AFCFrame.encode_raw(AFCFrame.op_data(), req.packet_num, <<>>, "abcdef")
            {:raw_and_close, binary_part(wire, 0, 43)}
          end
        ])

      assert {:error, %Error{reason: :closed}} = AFC.list_dir(afc2, "/")
      assert inspect(afc2) == "#Cordial.AFC<closed>"
      assert {:error, %Error{reason: :closed}} = AFC.list_dir(afc2, "/")

      # Immediate disconnect before header
      %{afc: afc3} = scripted_afc([:close])
      assert {:error, %Error{reason: :closed}} = AFC.list_dir(afc3, "/")
      assert inspect(afc3) == "#Cordial.AFC<closed>"
      assert {:error, %Error{reason: :closed}} = AFC.list_dir(afc3, "/")
    end

    test "deterministic Deadline: pre-send timeout leaves channel open, mid-flight timeout closes channel" do
      on_exit(&Deadline.clear_now/0)
      on_exit(fn -> Process.delete(ControlledTransport) end)

      %{afc: afc, id: id} =
        scripted_afc([{:data, "still-open\0"}, :silent], transport: ControlledTransport)

      # Pre-send expired deadline (timeout: 0) leaves channel OPEN
      Deadline.put_now(1_000)
      assert {:error, %Error{reason: :timeout}} = AFC.list_dir(afc, "/", timeout: 0)
      refute_received {:fake_transport_closed, ^id}
      refute_received {:afc_request, _}

      # Channel is still usable afterwards
      assert {:ok, ["still-open"]} = AFC.list_dir(afc, "/", timeout: 1_000)
      assert_received {:afc_request, %AFCFrame{packet_num: 1}}

      # Mid-flight timeout after send closes the channel
      Process.put(ControlledTransport, {:expire_after_send, 5_000})
      assert {:error, %Error{reason: :timeout}} = AFC.list_dir(afc, "/", timeout: 1_000)
      assert_received {:fake_transport_closed, ^id}
      assert {:error, %Error{reason: :closed}} = AFC.list_dir(afc, "/", timeout: 1_000)
    end

    test "transport raise during recv closes channel and propagates" do
      on_exit(fn -> Process.delete(ControlledTransport) end)
      %{afc: afc, id: id} = scripted_afc([{:data, "x\0"}], transport: ControlledTransport)

      Process.put(ControlledTransport, :raise_on_recv)

      assert_raise RuntimeError, "recv exploded", fn ->
        AFC.list_dir(afc, "/")
      end

      assert_received {:fake_transport_closed, ^id}
      assert {:error, %Error{reason: :closed}} = AFC.list_dir(afc, "/")
    end

    test "send failure, short read, and post-deadline reply close channel" do
      on_exit(&Deadline.clear_now/0)
      on_exit(fn -> Process.delete(ControlledTransport) end)

      %{afc: afc1, id: id1} = scripted_afc([{:data, "x\0"}], transport: ControlledTransport)
      Process.put(ControlledTransport, {:send_error, :econnreset})

      assert {:error, %Error{reason: :transport_error, detail: :econnreset}} =
               AFC.list_dir(afc1, "/")

      assert_received {:fake_transport_closed, ^id1}

      %{afc: afc2, id: id2} = scripted_afc([:silent], transport: ControlledTransport)
      Process.put(ControlledTransport, {:short_read, "short"})

      assert {:error, %Error{reason: :invalid_frame, detail: :incomplete_frame}} =
               AFC.list_dir(afc2, "/")

      assert_received {:fake_transport_closed, ^id2}

      %{afc: afc3, id: id3} = scripted_afc([{:data, "late\0"}], transport: ControlledTransport)
      Deadline.put_now(1_000)
      Process.put(ControlledTransport, {:expire_after_body_recv, 3_000})

      assert {:error, %Error{reason: :timeout}} = AFC.list_dir(afc3, "/", timeout: 1_000)
      assert_received {:fake_transport_closed, ^id3}
    end
  end

  describe "remote file handle cleanup (with_file/4 and read_file/3)" do
    test "releases exact remote handle on early return, raise, throw, and exit, and marks escaped handle closed" do
      # Early return after 1 chunk + escaped handle check
      %{afc: afc} =
        scripted_afc([
          {:open_res, 11},
          {:data, "part1"},
          {:status, 0},
          {:open_res, 12},
          {:status, 0},
          {:open_res, 13},
          {:status, 0},
          {:open_res, 14},
          {:status, 0}
        ])

      {chunk, escaped} =
        AFC.with_file(afc, "/a.bin", fn file ->
          {:ok, data} = AFC.read_chunk(file, 5)
          {data, file}
        end)

      assert chunk == "part1"
      assert inspect(escaped) == "#Cordial.AFC.File<handle: 11, mode: :read, closed>"
      assert_received {:afc_request, %AFCFrame{operation: 0x0D}}
      assert_received {:afc_request, %AFCFrame{operation: 0x0F}}

      assert_received {:afc_request,
                       %AFCFrame{operation: 0x14, header_payload: <<11::unsigned-little-64>>}}

      # Escaped handle returns :closed without any I/O
      assert {:error, %Error{reason: :closed}} = AFC.read_chunk(escaped, 5)
      refute_received {:afc_request, _}

      # Raise propagates and closes handle 12
      assert_raise RuntimeError, "boom", fn ->
        AFC.with_file(afc, "/b.bin", fn _file -> raise "boom" end)
      end

      assert_received {:afc_request, %AFCFrame{operation: 0x0D}}

      assert_received {:afc_request,
                       %AFCFrame{operation: 0x14, header_payload: <<12::unsigned-little-64>>}}

      # Throw propagates and closes handle 13
      assert catch_throw(AFC.with_file(afc, "/c.bin", fn _file -> throw(:early_halt) end)) ==
               :early_halt

      assert_received {:afc_request, %AFCFrame{operation: 0x0D}}

      assert_received {:afc_request,
                       %AFCFrame{operation: 0x14, header_payload: <<13::unsigned-little-64>>}}

      # Exit propagates and closes handle 14
      assert catch_exit(AFC.with_file(afc, "/d.bin", fn _file -> exit(:halt_reason) end)) ==
               :halt_reason

      assert_received {:afc_request, %AFCFrame{operation: 0x0D}}

      assert_received {:afc_request,
                       %AFCFrame{operation: 0x14, header_payload: <<14::unsigned-little-64>>}}
    end

    test "skips OP_FILE_CLOSE when channel already closed/desynced inside with_file" do
      %{afc: afc, id: id} =
        scripted_afc([
          {:open_res, 20},
          fn _req ->
            {:ok, bad} = AFCFrame.encode_raw(AFCFrame.op_data(), 999, <<>>, "bad")
            {:raw, bad}
          end
        ])

      assert {:error, %Error{reason: :invalid_frame, detail: {:packet_num_mismatch, 2, 999}}} =
               AFC.with_file(afc, "/bad.bin", fn file ->
                 AFC.read_chunk(file, 16)
               end)

      assert_received {:fake_transport_closed, ^id}
      assert_received {:afc_request, %AFCFrame{operation: 0x0D}}
      assert_received {:afc_request, %AFCFrame{operation: 0x0F}}
      refute_received {:afc_request, %AFCFrame{operation: 0x14}}
    end

    test "read_file fails fast on :max_bytes_exceeded, closes remote handle, and leaves channel open" do
      %{afc: afc, id: id} =
        scripted_afc([
          # 1. File of 6 bytes with max_bytes: 5, chunk_size: 4
          #    Req 1: min(4, 6) = 4 -> returns 4 bytes
          #    Req 2: min(4, 2) = 2 -> returns 2 bytes -> 6 > 5 -> max_bytes_exceeded
          {:open_res, 30},
          {:data, "abcd"},
          {:data, "ef"},
          {:status, 0},
          # 2. Exact boundary: 5 bytes with max_bytes: 5 succeeds
          {:open_res, 31},
          {:data, "12345"},
          {:data, <<>>},
          {:status, 0},
          # 3. max_bytes: 0 on empty file succeeds
          {:open_res, 32},
          {:data, <<>>},
          {:status, 0},
          # 4. max_bytes: 0 on 1-byte file fails with max_bytes_exceeded(0)
          {:open_res, 33},
          {:data, "x"},
          {:status, 0}
        ])

      assert {:error, %Error{reason: :max_bytes_exceeded, detail: 5}} =
               AFC.read_file(afc, "/too_big", max_bytes: 5, chunk_size: 4)

      assert_received {:afc_request, %AFCFrame{operation: 0x0D}}

      assert_received {:afc_request,
                       %AFCFrame{
                         operation: 0x0F,
                         header_payload: <<30::unsigned-little-64, 4::unsigned-little-64>>
                       }}

      assert_received {:afc_request,
                       %AFCFrame{
                         operation: 0x0F,
                         header_payload: <<30::unsigned-little-64, 2::unsigned-little-64>>
                       }}

      assert_received {:afc_request,
                       %AFCFrame{operation: 0x14, header_payload: <<30::unsigned-little-64>>}}

      refute_received {:fake_transport_closed, ^id}

      assert {:ok, "12345"} = AFC.read_file(afc, "/exact", max_bytes: 5, chunk_size: 16)
      assert {:ok, <<>>} = AFC.read_file(afc, "/empty", max_bytes: 0)

      assert {:error, %Error{reason: :max_bytes_exceeded, detail: 0}} =
               AFC.read_file(afc, "/nonempty", max_bytes: 0)

      refute_received {:fake_transport_closed, ^id}
    end

    test "read_file closes remote handle and leaves client open when overall deadline expires between chunks" do
      on_exit(&Deadline.clear_now/0)

      on_exit(fn ->
        Process.delete(ControlledTransport)
        Process.delete({ControlledTransport, :probe_count})
      end)

      %{afc: afc, id: id} =
        scripted_afc(
          [
            {:open_res, 44},
            {:data, "abcd"},
            {:status, 0},
            {:data, "still-alive\0"}
          ],
          transport: ControlledTransport
        )

      Deadline.put_now(1_000)
      # Probe 1 = OP_FILE_OPEN, Probe 2 = chunk 1 OP_FILE_READ, Probe 3 = chunk 2 OP_FILE_READ
      Process.put(ControlledTransport, {:expire_on_probe, 3, 3_000})

      assert {:error, %Error{reason: :timeout}} =
               AFC.read_file(afc, "/slow", chunk_size: 4, timeout: 1_000)

      assert_received {:afc_request, %AFCFrame{operation: 0x0D}}

      assert_received {:afc_request,
                       %AFCFrame{
                         operation: 0x0F,
                         header_payload: <<44::unsigned-little-64, 4::unsigned-little-64>>
                       }}

      assert_received {:afc_request,
                       %AFCFrame{operation: 0x14, header_payload: <<44::unsigned-little-64>>}}

      refute_received {:fake_transport_closed, ^id}
      assert {:ok, ["still-alive"]} = AFC.list_dir(afc, "/", timeout: 1_000)
    end

    test "read_chunk clamps requested size to max_frame_size - 40 and rejects oversized peer replies" do
      %{afc: afc1} =
        scripted_afc(
          [
            {:open_res, 50},
            {:data, String.duplicate("a", 24)},
            {:status, 0}
          ],
          max_frame_size: 64
        )

      assert {:ok, data} =
               AFC.with_file(afc1, "/clamped.bin", fn file ->
                 AFC.read_chunk(file, 1_000)
               end)

      assert byte_size(data) == 24
      assert_received {:afc_request, %AFCFrame{operation: 0x0D}}

      assert_received {:afc_request,
                       %AFCFrame{
                         operation: 0x0F,
                         header_payload: <<50::unsigned-little-64, 24::unsigned-little-64>>
                       }}

      assert_received {:afc_request,
                       %AFCFrame{operation: 0x14, header_payload: <<50::unsigned-little-64>>}}

      %{afc: afc2, id: id2} =
        scripted_afc([
          {:open_res, 51},
          {:data, "too-many-bytes"}
        ])

      assert {:error, %Error{reason: :invalid_frame, detail: :read_reply_too_large}} =
               AFC.with_file(afc2, "/lying.bin", fn file ->
                 AFC.read_chunk(file, 4)
               end)

      assert_received {:fake_transport_closed, ^id2}
      assert {:error, %Error{reason: :closed}} = AFC.list_dir(afc2, "/")
    end

    test "controlling_process/2 transfers ownership and returns :closed after close/1" do
      %{afc: afc} = scripted_afc([{:data, "transferred\0"}])

      parent = self()

      child =
        spawn_link(fn ->
          receive do
            {:go, transferred_afc} ->
              send(parent, {:child_result, AFC.list_dir(transferred_afc, "/")})
          end
        end)

      assert :ok = AFC.controlling_process(afc, child)
      send(child, {:go, afc})
      assert_receive {:child_result, {:ok, ["transferred"]}}, 5_000

      assert :ok = AFC.close(afc)
      assert {:error, %Error{reason: :closed}} = AFC.controlling_process(afc, self())
    end
  end

  # ---------------------------------------------------------------------------
  # End-to-end MockUsbmuxd tests
  # ---------------------------------------------------------------------------

  describe "end-to-end via MockUsbmuxd" do
    test "opens default com.apple.afc via open/2 and with_client/3 with zero leftover workers", %{
      tls: tls
    } do
      {_mock, ep} = start_mock_afc(tls: tls)
      {:ok, device} = Cordial.device("UDID-AFC-1", endpoint: ep)
      before_open = Process.info(self(), [:links, :monitors])

      {:ok, afc} = AFC.open(device)
      assert {:ok, ["DCIM", "hello.txt"]} = AFC.list_dir(afc, "/")
      assert {:ok, %FileInfo{type: :regular, size: 11}} = AFC.stat(afc, "/hello.txt")
      assert {:ok, "hello world"} = AFC.read_file(afc, "/hello.txt", chunk_size: 4)
      assert :ok = AFC.close(afc)
      assert Process.info(self(), [:links, :monitors]) == before_open

      before_scoped = Process.info(self(), [:links, :monitors])

      {result, escaped} =
        AFC.with_client("UDID-AFC-1", [endpoint: ep], fn client ->
          {AFC.read_file(client, "/hello.txt"), client}
        end)

      assert result == {:ok, "hello world"}
      assert {:error, %Error{reason: :closed}} = AFC.list_dir(escaped, "/")
      assert Process.info(self(), [:links, :monitors]) == before_scoped
    end

    test "supports custom service: option (e.g. com.apple.crashreportcopymobile)", %{tls: tls} do
      {_mock, ep} = start_mock_afc(tls: tls, service: "com.apple.crashreportcopymobile")

      assert {:ok, ["DCIM", "hello.txt"]} =
               AFC.with_client(
                 "UDID-AFC-1",
                 [endpoint: ep, service: "com.apple.crashreportcopymobile"],
                 &AFC.list_dir(&1, "/")
               )
    end

    test "preserves a borrowed Cordial.Session on normal return and on raising callback", %{
      tls: tls
    } do
      {mock, ep} = start_mock_afc(tls: tls)

      {:ok, conn} = Lockdown.connect("UDID-AFC-1", endpoint: ep)
      {:ok, session} = Lockdown.start_session(conn)
      on_exit(fn -> Lockdown.close(session) end)
      MockUsbmuxd.clear_events(mock)

      assert {:ok, "hello world"} =
               AFC.with_client(session, &AFC.read_file(&1, "/hello.txt"))

      assert_raise RuntimeError, "callback failed", fn ->
        AFC.with_client(session, fn _afc -> raise "callback failed" end)
      end

      refute Enum.any?(MockUsbmuxd.events(mock), &match?({:stop_session, _}, &1))
      assert {:ok, "Mock iPhone"} == Lockdown.get_value(session, key: "DeviceName")
    end

    test "supports HouseArrest plist handshake followed by AFC.from_channel/1 handoff", %{
      tls: tls
    } do
      {_mock, ep} =
        start_mock_afc(
          tls: tls,
          service: "com.apple.mobile.house_arrest",
          house_arrest?: true
        )

      result =
        Cordial.with_service(
          "UDID-AFC-1",
          "com.apple.mobile.house_arrest",
          [endpoint: ep],
          fn ch ->
            assert {:ok, %{"Status" => "Complete"}} =
                     Channel.request_plist(
                       ch,
                       %{"Command" => "VendContainer", "Identifier" => "com.example.app"},
                       5_000
                     )

            afc = AFC.from_channel(ch)

            with {:ok, entries} <- AFC.list_dir(afc, "/"),
                 {:ok, contents} <- AFC.read_file(afc, "/hello.txt") do
              {:ok, entries, contents}
            end
          end
        )

      assert result == {:ok, ["DCIM", "hello.txt"], "hello world"}

      assert_received {:house_arrest_request,
                       %{"Command" => "VendContainer", "Identifier" => "com.example.app"}}
    end
  end
end
