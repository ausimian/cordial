defmodule Cordial.ChannelTest do
  use ExUnit.Case, async: true

  alias Cordial.{Channel, Error}
  alias Cordial.Test.{FakeTransport, MockUsbmuxd, Sync}
  alias Cordial.Transport.Socket
  alias Cordial.Wire.LengthFrame

  defmodule RawReasonTransport do
    @behaviour Cordial.Transport

    @impl true
    def connect(_ep), do: {:error, :econnrefused}

    @impl true
    def send(:closed_sock, _data), do: {:error, :closed}
    def send(:err_sock, _data), do: {:error, :econnreset}
    def send({:send_timeout, _pid}, _data), do: {:error, :timeout}
    def send(_sock, _data), do: :ok

    @impl true
    def recv(:timeout_sock, _len, _t), do: {:error, :timeout}
    def recv(:closed_sock, _len, _t), do: {:error, :closed}
    def recv(:err_sock, _len, _t), do: {:error, :epipe}
    def recv({:midframe_err, _pid}, 4, _t), do: {:ok, <<8::unsigned-big-32>>}
    def recv({:midframe_err, _pid}, 8, _t), do: {:error, :econnreset}
    def recv(_sock, _len, _t), do: {:ok, <<>>}

    @impl true
    def setopts(:err_sock, _opts), do: {:error, :einval}
    def setopts(_sock, _opts), do: :ok

    @impl true
    def controlling_process(:err_sock, _pid), do: {:error, :not_owner}
    def controlling_process(_sock, _pid), do: :ok

    @impl true
    def upgrade_tls(_sock, _creds), do: {:error, :not_supported}

    @impl true
    def close({:midframe_err, pid}) do
      Kernel.send(pid, :midframe_closed)
      :ok
    end

    def close({:send_timeout, pid}) do
      Kernel.send(pid, :send_timeout_closed)
      :ok
    end

    def close(_sock), do: :ok

    @impl true
    def handle_msg({:raw_data, bin}, :sock), do: {:data, bin}
    def handle_msg(:raw_closed, :sock), do: :closed
    def handle_msg({:raw_err, reason}, :sock), do: {:error, reason}
    def handle_msg(_msg, _sock), do: :ignore
  end

  setup_all do
    {:ok, tls: MockUsbmuxd.tls_materials()}
  end

  defp listen_unix do
    path = Sync.temp_socket_path("cordial_chan")
    File.rm(path)

    {:ok, listen} =
      :gen_tcp.listen(0, [:binary, {:ifaddr, {:local, path}}, {:active, false}, {:packet, :raw}])

    on_exit(fn ->
      :gen_tcp.close(listen)
      File.rm(path)
    end)

    {listen, path}
  end

  defp listen_tcp(extra_opts) do
    {:ok, listen} =
      :gen_tcp.listen(
        0,
        [:binary, {:ip, {127, 0, 0, 1}}, {:active, false}, {:packet, :raw}] ++ extra_opts
      )

    {:ok, port} = :inet.port(listen)
    on_exit(fn -> :gen_tcp.close(listen) end)
    {listen, port}
  end

  describe "raw socket operations" do
    test "supports send, recv, setopts, controlling_process, handle_msg, and idempotent close over Unix socket" do
      {listen, path} = listen_unix()
      parent = self()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          {:ok, "hello"} = :gen_tcp.recv(peer, 5, 5_000)
          :ok = :gen_tcp.send(peer, "world")
          receive do: (:send_active -> :ok)
          :ok = :gen_tcp.send(peer, "push")
          :gen_tcp.close(peer)
        end)

      {:ok, sock} = Socket.connect({:local, path})
      ch = Channel.new(Socket, sock)
      assert %Channel{transport: Socket, socket: ^sock, ssl?: false} = ch

      assert :ok == Channel.send(ch, ["hel", "lo"])
      assert {:ok, "world"} == Channel.recv(ch, 5, 5_000)

      receiver =
        spawn_link(fn ->
          receive do
            {:take, handed} ->
              :ok = Channel.setopts(handed, active: true)
              send(parent, :armed)

              receive do
                m1 -> send(parent, {:m1, Channel.handle_msg(handed, m1)})
              end

              receive do
                m2 -> send(parent, {:m2, Channel.handle_msg(handed, m2)})
              end
          end
        end)

      assert :ok == Channel.controlling_process(ch, receiver)
      send(receiver, {:take, ch})
      assert_receive :armed, 5_000

      send(server.pid, :send_active)
      assert_receive {:m1, {:data, "push"}}, 5_000
      assert_receive {:m2, :closed}, 5_000

      assert :ignore == Channel.handle_msg(ch, :unrelated)
      assert :ok == Channel.close(ch)
      assert :ok == Channel.close(ch)

      Task.await(server, 5_000)
    end

    test "normalizes raw transport errors and invalid channel structs into %Cordial.Error{}" do
      assert {:error, %Error{reason: :closed}} =
               Channel.send(Channel.new(RawReasonTransport, :closed_sock), "x")

      assert {:error, %Error{reason: :transport_error, detail: :econnreset}} =
               Channel.send(Channel.new(RawReasonTransport, :err_sock), "x")

      assert {:error, %Error{reason: :timeout}} =
               Channel.recv(Channel.new(RawReasonTransport, :timeout_sock), 4, 10)

      assert {:error, %Error{reason: :closed}} =
               Channel.recv(Channel.new(RawReasonTransport, :closed_sock), 4, 10)

      assert {:error, %Error{reason: :transport_error, detail: :epipe}} =
               Channel.recv(Channel.new(RawReasonTransport, :err_sock), 4, 10)

      assert {:error, %Error{reason: :transport_error, detail: :einval}} =
               Channel.setopts(Channel.new(RawReasonTransport, :err_sock), active: :once)

      assert {:error, %Error{reason: :transport_error, detail: :not_owner}} =
               Channel.controlling_process(Channel.new(RawReasonTransport, :err_sock), self())

      sock_ch = Channel.new(RawReasonTransport, :sock)
      assert {:data, "abc"} == Channel.handle_msg(sock_ch, {:raw_data, "abc"})
      assert :closed == Channel.handle_msg(sock_ch, :raw_closed)

      assert {:error, %Error{reason: :transport_error, detail: :econnreset}} ==
               Channel.handle_msg(sock_ch, {:raw_err, :econnreset})

      assert :ignore == Channel.handle_msg(sock_ch, :other)

      assert {:error, %Error{reason: :transport_error, detail: :invalid_channel}} =
               Channel.send(:not_a_channel, "x")

      assert {:error, %Error{reason: :transport_error, detail: :invalid_channel}} =
               Channel.recv(:not_a_channel, 4, 10)

      assert {:error, %Error{reason: :transport_error, detail: :invalid_channel}} =
               Channel.recv_plist(:not_a_channel, 10)

      assert {:error, %Error{reason: :transport_error, detail: :invalid_channel}} =
               Channel.request_plist(:not_a_channel, %{}, 10)

      assert :ignore == Channel.handle_msg(:not_a_channel, :msg)
      assert :ok == Channel.close(:not_a_channel)
    end
  end

  describe "4-byte BE length-prefixed plist helpers" do
    test "send_plist, recv_plist, and request_plist handle XML and binary plists over plaintext" do
      {listen, path} = listen_unix()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)

          # Receive first plist and echo back as XML plist
          {:ok, <<len1::unsigned-big-32>>} = :gen_tcp.recv(peer, 4, 5_000)
          {:ok, body1} = :gen_tcp.recv(peer, len1, 5_000)
          {:ok, %{"Request" => "Ping", "Seq" => 1}} = LengthFrame.decode_raw_plist(body1)

          {:ok, xml_reply} = LengthFrame.encode_plist(%{"Status" => "Pong", "Seq" => 1}, :xml)
          :ok = :gen_tcp.send(peer, xml_reply)

          # Receive second plist and reply as binary plist (bplist00)
          {:ok, <<len2::unsigned-big-32>>} = :gen_tcp.recv(peer, 4, 5_000)
          {:ok, body2} = :gen_tcp.recv(peer, len2, 5_000)
          {:ok, %{"Request" => "Binary"}} = LengthFrame.decode_raw_plist(body2)

          {:ok, bin_reply} =
            LengthFrame.encode_plist(%{"Format" => "binary", "Items" => [1, 2, 3]}, :binary)

          :ok = :gen_tcp.send(peer, bin_reply)
          :gen_tcp.close(peer)
        end)

      {:ok, sock} = Socket.connect({:local, path})
      ch = Channel.new(Socket, sock)

      assert :ok == Channel.send_plist(ch, %{"Request" => "Ping", "Seq" => 1})
      assert {:ok, %{"Status" => "Pong", "Seq" => 1}} == Channel.recv_plist(ch, 5_000)

      assert {:ok, %{"Format" => "binary", "Items" => [1, 2, 3]}} ==
               Channel.request_plist(ch, %{"Request" => "Binary"}, 5_000)

      assert :ok == Channel.close(ch)
      Task.await(server, 5_000)
    end

    test "request_plist and active handle_msg work identically over TLS channels", %{tls: tls} do
      {listen, path} = listen_unix()
      parent = self()

      server =
        spawn_link(fn ->
          {:ok, tcp_peer} = :gen_tcp.accept(listen, 5_000)
          {:ok, ssl_peer} = :ssl.handshake(tcp_peer, tls.server_ssl_opts, 5_000)

          {:ok, <<len::unsigned-big-32>>} = :ssl.recv(ssl_peer, 4, 5_000)
          {:ok, body} = :ssl.recv(ssl_peer, len, 5_000)
          {:ok, %{"Request" => "SecureHello"}} = LengthFrame.decode_raw_plist(body)

          {:ok, reply} = LengthFrame.encode_plist(%{"Status" => "SecureOK"})
          :ok = :ssl.send(ssl_peer, reply)
          :ok = :ssl.send(ssl_peer, "tls-active-chunk")
          receive do: (:close_now -> :ok)
          :ssl.close(ssl_peer)
          send(parent, :server_done)
        end)

      {:ok, tcp_sock} = Socket.connect({:local, path})
      {:ok, ssl_sock} = Socket.upgrade_tls(tcp_sock, tls.pair_record)
      ch = Channel.new(Socket, ssl_sock, true)
      assert ch.ssl? == true

      assert {:ok, %{"Status" => "SecureOK"}} ==
               Channel.request_plist(ch, %{"Request" => "SecureHello"}, 5_000)

      assert :ok == Channel.setopts(ch, active: :once)
      assert_receive {:ssl, _, _} = msg, 5_000
      assert {:data, "tls-active-chunk"} == Channel.handle_msg(ch, msg)

      assert :ok == Channel.setopts(ch, active: :once)
      send(server, :close_now)
      assert_receive {:ssl_closed, _} = close_msg, 5_000
      assert :closed == Channel.handle_msg(ch, close_msg)

      assert :ok == Channel.close(ch)
      assert_receive :server_done, 5_000
    end

    test "recv_plist handles zero-length header without blocking, oversized headers, malformed plist, and timeout" do
      {listen, path} = listen_unix()

      server =
        Task.async(fn ->
          # 1. Zero-length header (must NOT trigger recv(sock, 0) blocking wait)
          {:ok, p1} = :gen_tcp.accept(listen, 5_000)
          :ok = :gen_tcp.send(p1, <<0::unsigned-big-32>>)
          receive do: (:next1 -> :ok)
          :gen_tcp.close(p1)

          # 2. Oversized length header (> 16 MiB)
          {:ok, p2} = :gen_tcp.accept(listen, 5_000)
          :ok = :gen_tcp.send(p2, <<20_000_000::unsigned-big-32>>)
          receive do: (:next2 -> :ok)
          :gen_tcp.close(p2)

          # 3. Malformed plist payload
          {:ok, p3} = :gen_tcp.accept(listen, 5_000)
          bad = "not-a-plist"
          :ok = :gen_tcp.send(p3, <<byte_size(bad)::unsigned-big-32, bad::binary>>)
          :gen_tcp.close(p3)

          # 4. Silent peer for timeout
          {:ok, p4} = :gen_tcp.accept(listen, 5_000)
          receive do: (:done -> :ok)
          :gen_tcp.close(p4)
        end)

      {:ok, s1} = Socket.connect({:local, path})
      ch1 = Channel.new(Socket, s1)

      assert {:error, %Error{reason: :invalid_frame, detail: {:plist_decode, _}}} =
               Channel.recv_plist(ch1, 5_000)

      Channel.close(ch1)
      send(server.pid, :next1)

      {:ok, s2} = Socket.connect({:local, path})
      ch2 = Channel.new(Socket, s2)

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               Channel.recv_plist(ch2, 5_000)

      Channel.close(ch2)
      send(server.pid, :next2)

      {:ok, s3} = Socket.connect({:local, path})
      ch3 = Channel.new(Socket, s3)

      assert {:error, %Error{reason: :invalid_frame, detail: {:plist_decode, _}}} =
               Channel.recv_plist(ch3, 5_000)

      Channel.close(ch3)

      {:ok, s4} = Socket.connect({:local, path})
      ch4 = Channel.new(Socket, s4)
      assert {:error, %Error{reason: :timeout}} = Channel.recv_plist(ch4, 30)
      assert {:error, %Error{reason: :invalid_option}} = Channel.recv_plist(ch4, -1)
      assert {:error, %Error{reason: :invalid_option}} = Channel.request_plist(ch4, %{}, -1)
      Channel.close(ch4)
      send(server.pid, :done)

      Task.await(server, 5_000)
    end

    test "recv_plist closes the channel on mid-frame payload timeout to prevent frame desync" do
      {listen, path} = listen_unix()
      parent = self()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          # Send a 4-byte length header claiming 64 bytes, then stall the payload
          :ok = :gen_tcp.send(peer, <<64::unsigned-big-32>>)
          send(parent, :header_sent)
          receive do: (:release -> :ok)
          _ = :gen_tcp.send(peer, :binary.copy("x", 64))
          :gen_tcp.close(peer)
        end)

      {:ok, sock} = Socket.connect({:local, path})
      ch = Channel.new(Socket, sock)
      assert_receive :header_sent, 5_000

      assert {:error, %Error{reason: :timeout, detail: :partial_frame}} =
               Channel.recv_plist(ch, 150)

      send(server.pid, :release)

      # Subsequent reads see :closed instead of interpreting delayed payload as a header
      assert {:error, %Error{reason: :closed}} = Channel.recv_plist(ch, 200)

      Task.await(server, 5_000)
    end

    test "recv_plist closes the channel after rejecting an oversized length header to prevent frame desync" do
      {listen, path} = listen_unix()
      parent = self()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)

          # Send an oversized length header followed by unread payload bytes that
          # would otherwise decode as a valid frame if the channel stayed open.
          {:ok, trailing_frame} = LengthFrame.encode_plist(%{"Misframed" => true})
          :ok = :gen_tcp.send(peer, <<20_000_000::unsigned-big-32, trailing_frame::binary>>)

          # Keep peer open and wait for client-initiated EOF after rejection
          eof = :gen_tcp.recv(peer, 1, 5_000)
          send(parent, {:peer_saw, eof})

          receive do: (:close_peer -> :ok)
          :gen_tcp.close(peer)
        end)

      {:ok, sock} = Socket.connect({:local, path})
      ch = Channel.new(Socket, sock)

      assert {:error, %Error{reason: :invalid_frame, detail: :frame_too_large}} =
               Channel.recv_plist(ch, 5_000)

      # Server must observe client-initiated EOF while still holding its socket open
      assert_receive {:peer_saw, {:error, :closed}}, 5_000

      # Subsequent reads must fail with :closed instead of misframing unread payload bytes
      assert {:error, %Error{reason: :closed}} = Channel.recv_plist(ch, 200)

      send(server.pid, :close_peer)
      Task.await(server, 5_000)
    end

    test "recv_plist closes the channel on mid-frame payload transport error" do
      ch = Channel.new(RawReasonTransport, {:midframe_err, self()})

      assert {:error, %Error{reason: :transport_error, detail: :econnreset}} =
               Channel.recv_plist(ch, 200)

      assert_receive :midframe_closed, 1_000
    end

    test "request_plist closes the channel on reply header timeout so a late reply cannot desync retries" do
      {listen, path} = listen_unix()
      parent = self()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          {:ok, <<len::unsigned-big-32>>} = :gen_tcp.recv(peer, 4, 5_000)
          {:ok, body} = :gen_tcp.recv(peer, len, 5_000)
          {:ok, %{"Request" => "First"}} = LengthFrame.decode_raw_plist(body)

          # Keep peer open and wait for client-initiated EOF on timeout
          eof = :gen_tcp.recv(peer, 1, 5_000)
          send(parent, {:peer_saw, eof})

          # Attempt to send a late reply while peer is still open
          {:ok, late_reply} = LengthFrame.encode_plist(%{"Reply" => "First"})
          _ = :gen_tcp.send(peer, late_reply)

          receive do: (:close_peer -> :ok)
          :gen_tcp.close(peer)
        end)

      {:ok, sock} = Socket.connect({:local, path})
      ch = Channel.new(Socket, sock)

      assert {:error, %Error{reason: :timeout, detail: nil}} =
               Channel.request_plist(ch, %{"Request" => "First"}, 250)

      # Server must observe EOF while still holding its socket open
      assert_receive {:peer_saw, {:error, :closed}}, 5_000

      assert {:error, %Error{reason: :closed}} =
               Channel.request_plist(ch, %{"Request" => "Second"}, 200)

      assert {:error, %Error{reason: :closed}} = Channel.recv_plist(ch, 200)

      send(server.pid, :close_peer)
      Task.await(server, 5_000)
    end

    test "standalone recv_plist header timeout leaves the channel open and retryable" do
      {listen, path} = listen_unix()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          receive do: (:send_reply -> :ok)
          {:ok, reply} = LengthFrame.encode_plist(%{"Event" => "Ready"})
          :ok = :gen_tcp.send(peer, reply)
          :gen_tcp.close(peer)
        end)

      {:ok, sock} = Socket.connect({:local, path})
      ch = Channel.new(Socket, sock)

      assert {:error, %Error{reason: :timeout, detail: nil}} = Channel.recv_plist(ch, 30)

      send(server.pid, :send_reply)
      assert {:ok, %{"Event" => "Ready"}} == Channel.recv_plist(ch, 5_000)

      assert :ok == Channel.close(ch)
      Task.await(server, 5_000)
    end

    test "request_plist bounds a backpressured TCP send within timeout and closes the channel" do
      {listen, port} = listen_tcp(recbuf: 4_096)

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          receive do: (:close_peer -> :ok)
          :gen_tcp.close(peer)
        end)

      {:ok, sock} = Socket.connect({:tcp, "127.0.0.1", port})
      assert :ok == Socket.setopts(sock, sndbuf: 4_096)
      assert :ok == Socket.send(sock, :binary.copy(<<1>>, 2_000_000))
      ch = Channel.new(Socket, sock)

      large_req = %{"Blob" => String.duplicate("a", 65_536)}
      started_ms = System.monotonic_time(:millisecond)

      assert {:error, %Error{reason: :timeout, detail: nil}} =
               Channel.request_plist(ch, large_req, 250)

      elapsed_ms = System.monotonic_time(:millisecond) - started_ms
      assert elapsed_ms < 2_000

      # Channel must be closed so subsequent calls cannot see a partially written frame
      assert {:error, %Error{reason: :closed}} =
               Channel.request_plist(ch, %{"Request" => "AfterTimeout"}, 200)

      assert {:error, %Error{reason: :closed}} = Channel.recv_plist(ch, 200)
      assert {:error, %Error{reason: :closed}} = Channel.send(ch, "x")

      send(server.pid, :close_peer)
      Task.await(server, 5_000)
    end

    test "request_plist bounds a backpressured TLS send within timeout and closes the channel", %{
      tls: tls
    } do
      {listen, port} = listen_tcp(recbuf: 4_096)

      server =
        Task.async(fn ->
          {:ok, tcp_peer} = :gen_tcp.accept(listen, 5_000)
          {:ok, ssl_peer} = :ssl.handshake(tcp_peer, tls.server_ssl_opts, 5_000)
          receive do: (:close_peer -> :ok)
          :ssl.close(ssl_peer)
        end)

      {:ok, tcp_sock} = Socket.connect({:tcp, "127.0.0.1", port})
      assert :ok == Socket.setopts(tcp_sock, sndbuf: 4_096)
      {:ok, ssl_sock} = Socket.upgrade_tls(tcp_sock, tls.pair_record)
      assert :ok == Socket.send(ssl_sock, :binary.copy(<<1>>, 2_000_000))
      ch = Channel.new(Socket, ssl_sock, true)

      large_req = %{"Blob" => String.duplicate("a", 65_536)}
      started_ms = System.monotonic_time(:millisecond)

      assert {:error, %Error{reason: :timeout, detail: nil}} =
               Channel.request_plist(ch, large_req, 250)

      elapsed_ms = System.monotonic_time(:millisecond) - started_ms
      assert elapsed_ms < 2_000

      assert {:error, %Error{reason: :closed}} = Channel.send(ch, "x")
      assert {:error, %Error{reason: :closed}} = Channel.recv_plist(ch, 200)

      send(server.pid, :close_peer)
      Task.await(server, 5_000)
    end

    test "request_plist bounds a backpressured Unix-socket TLS send promptly without graceful shutdown stall",
         %{tls: tls} do
      {listen, path} = listen_unix()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)
          {:ok, ssl_peer} = :ssl.handshake(peer, tls.server_ssl_opts, 5_000)
          receive do: (:close_peer -> :ok)
          :ssl.close(ssl_peer)
        end)

      {:ok, unix_sock} = Socket.connect({:local, path})
      assert :ok == Socket.setopts(unix_sock, sndbuf: 4_096)
      {:ok, ssl_sock} = Socket.upgrade_tls(unix_sock, tls.pair_record)
      assert :ok == Socket.send(ssl_sock, :binary.copy(<<1>>, 2_000_000))
      ch = Channel.new(Socket, ssl_sock, true)

      large_req = %{"Blob" => String.duplicate("a", 65_536)}
      started_ms = System.monotonic_time(:millisecond)

      assert {:error, %Error{reason: :timeout, detail: nil}} =
               Channel.request_plist(ch, large_req, 250)

      elapsed_ms = System.monotonic_time(:millisecond) - started_ms
      assert elapsed_ms < 2_000

      assert {:error, %Error{reason: :closed}} = Channel.send(ch, "x")
      assert {:error, %Error{reason: :closed}} = Channel.recv_plist(ch, 200)

      send(server.pid, :close_peer)
      Task.await(server, 5_000)
    end

    test "request_plist restores caller-configured send_timeout options after normal requests" do
      {listen, path} = listen_unix()

      server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(listen, 5_000)

          for seq <- 1..2 do
            {:ok, <<len::unsigned-big-32>>} = :gen_tcp.recv(peer, 4, 5_000)
            {:ok, body} = :gen_tcp.recv(peer, len, 5_000)
            {:ok, %{"Seq" => ^seq}} = LengthFrame.decode_raw_plist(body)
            {:ok, reply} = LengthFrame.encode_plist(%{"Ack" => seq})
            :ok = :gen_tcp.send(peer, reply)
          end

          :gen_tcp.close(peer)
        end)

      {:ok, sock} = Socket.connect({:local, path})
      ch = Channel.new(Socket, sock)
      assert :ok == Channel.setopts(ch, send_timeout: 1_234, send_timeout_close: true)

      assert {:ok, %{"Ack" => 1}} == Channel.request_plist(ch, %{"Seq" => 1}, 5_000)

      assert {:ok, opts_after_finite} =
               :inet.getopts(sock.socket, [:send_timeout, :send_timeout_close])

      assert Keyword.fetch!(opts_after_finite, :send_timeout) == 1_234
      assert Keyword.fetch!(opts_after_finite, :send_timeout_close) == true

      assert {:ok, %{"Ack" => 2}} == Channel.request_plist(ch, %{"Seq" => 2}, :infinity)

      assert {:ok, opts_after_inf} =
               :inet.getopts(sock.socket, [:send_timeout, :send_timeout_close])

      assert Keyword.fetch!(opts_after_inf, :send_timeout) == 1_234
      assert Keyword.fetch!(opts_after_inf, :send_timeout_close) == true

      assert :ok == Channel.close(ch)
      Task.await(server, 5_000)
    end

    test "request_plist closes custom transport on send timeout and works with FakeTransport" do
      timeout_ch = Channel.new(RawReasonTransport, {:send_timeout, self()})

      assert {:error, %Error{reason: :timeout}} =
               Channel.request_plist(timeout_ch, %{"Request" => "Ping"}, 100)

      assert_receive :send_timeout_closed, 1_000

      {:ok, endpoint} = FakeTransport.start_link()
      on_exit(fn -> if Process.alive?(endpoint), do: GenServer.stop(endpoint) end)

      peer =
        Task.async(fn ->
          :ok = FakeTransport.attach_peer(endpoint)
          {:ok, frame} = FakeTransport.peer_recv(endpoint, 5_000)
          {:ok, %{"Request" => "FakePing"}} = LengthFrame.decode_plist(frame)
          {:ok, reply} = LengthFrame.encode_plist(%{"Status" => "FakePong"})
          :ok = FakeTransport.peer_send(endpoint, reply)
        end)

      {:ok, fake_sock} = FakeTransport.connect(endpoint)
      fake_ch = Channel.new(FakeTransport, fake_sock)

      assert {:ok, %{"Status" => "FakePong"}} ==
               Channel.request_plist(fake_ch, %{"Request" => "FakePing"}, 1_000)

      assert :ok == Channel.close(fake_ch)
      Task.await(peer, 5_000)
    end
  end
end
