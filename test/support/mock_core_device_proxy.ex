defmodule Cordial.Test.MockCoreDeviceProxy do
  @moduledoc false

  # Reusable mock device-side `CoreDeviceProxy` handler backed by a second
  # `SmolNet` IPv6 userspace stack for end-to-end tests without physical hardware.

  @compile {:no_warn_undefined, [SmolNet, SmolNet.Inet6.Tcp]}

  alias Cordial.Wire.{CDTunnel, IPv6Frame}

  @default_client_addr "fd58:8c92:8961::2"
  @default_netmask "ffff:ffff:ffff:ffff::"
  @default_server_addr "fd58:8c92:8961::1"
  @default_server_ip {0xFD58, 0x8C92, 0x8961, 0, 0, 0, 0, 1}
  @default_rsd_port 58_783
  @default_server_mtu 16_000

  @doc """
  Returns a `MockUsbmuxd` service handler function `(mode, sock) -> :ok` that
  speaks the `CDTunnel` handshake and bridges raw IPv6 packets to a second
  `SmolNet` userspace stack running a TCP server on `:rsd_port`.

  ## Options

    * `:notify` — PID receiving lifecycle/test messages (`{:proxy_started, pid, stack}`,
      `{:proxy_handshake, req_mtu}`, `{:proxy_closed, reason}`).
    * `:client_address` — IPv6 address string assigned to the client.
    * `:netmask` — IPv6 netmask string assigned to the client.
    * `:server_address` — IPv6 address string of the mock device stack.
    * `:server_ip` — IPv6 tuple matching `:server_address`.
    * `:server_mtu` — MTU advertised by the mock device (default `16_000`).
    * `:rsd_port` — TCP port advertised as `serverRSDPort` (default `58_783`).
    * `:handshake_mode` — `:ok` (default), `:bad_magic`, `:bad_json`,
      `:bad_netmask`, `:bad_mtu`, `:bad_port`, `:close_before_reply`, `:stall`,
      or `{:coalesce_after_handshake, binary()}`.
    * `:server_handler` — function `(client_sock) -> any()` invoked per accepted
      TCP connection on `:rsd_port` (defaults to an echo server).
    * `:extra_services` — optional map or list of `{port, handler_fun}` pairs
      listening on additional TCP ports on the same mock device `SmolNet` stack.
  """
  def handler(opts \\ []) do
    fn mode, sock ->
      run(mode, sock, opts)
    end
  end

  defp run(mode, sock, opts) do
    notify = Keyword.get(opts, :notify)
    handshake_mode = Keyword.get(opts, :handshake_mode, :ok)

    case recv_client_handshake(mode, sock) do
      {:ok, req_mtu} ->
        if notify, do: send(notify, {:proxy_handshake, req_mtu})
        handle_handshake_mode(mode, sock, req_mtu, handshake_mode, opts, notify)

      {:error, reason} ->
        if notify, do: send(notify, {:proxy_closed, reason})
        :ok
    end
  end

  defp handle_handshake_mode(_mode, _sock, _req_mtu, :close_before_reply, _opts, notify) do
    if notify, do: send(notify, {:proxy_closed, :closed_before_reply})
    :ok
  end

  defp handle_handshake_mode(mode, sock, _req_mtu, :stall, _opts, notify) do
    if notify, do: send(notify, {:proxy_stalled, self()})

    receive do
      :force_close -> :ok
    after
      10_000 -> :ok
    end

    _ = mode
    _ = sock
    if notify, do: send(notify, {:proxy_closed, :stalled})
    :ok
  end

  defp handle_handshake_mode(mode, sock, _req_mtu, :bad_magic, _opts, notify) do
    _ = send_raw(mode, sock, <<"NotMagic", 2::unsigned-big-16, "{}">>)
    if notify, do: send(notify, {:proxy_closed, :bad_magic})
    :ok
  end

  defp handle_handshake_mode(mode, sock, _req_mtu, :bad_json, _opts, notify) do
    {:ok, frame} = CDTunnel.encode_raw("{not-json")
    _ = send_raw(mode, sock, frame)
    if notify, do: send(notify, {:proxy_closed, :bad_json})
    :ok
  end

  defp handle_handshake_mode(mode, sock, _req_mtu, :bad_netmask, opts, notify) do
    send_bad_handshake(mode, sock, opts, %{"netmask" => "ffff:0000:ffff::"})
    if notify, do: send(notify, {:proxy_closed, :bad_netmask})
    :ok
  end

  defp handle_handshake_mode(mode, sock, _req_mtu, :bad_mtu, opts, notify) do
    send_bad_handshake(mode, sock, opts, %{"mtu" => 500})
    if notify, do: send(notify, {:proxy_closed, :bad_mtu})
    :ok
  end

  defp handle_handshake_mode(mode, sock, _req_mtu, :bad_port, opts, notify) do
    resp =
      JSON.encode!(%{
        "type" => "serverHandshakeResponse",
        "clientParameters" => %{
          "address" => Keyword.get(opts, :client_address, @default_client_addr),
          "netmask" => Keyword.get(opts, :netmask, @default_netmask),
          "mtu" => Keyword.get(opts, :server_mtu, @default_server_mtu)
        },
        "serverAddress" => Keyword.get(opts, :server_address, @default_server_addr),
        "serverRSDPort" => 0
      })

    {:ok, frame} = CDTunnel.encode_raw(resp)
    _ = send_raw(mode, sock, frame)
    if notify, do: send(notify, {:proxy_closed, :bad_port})
    :ok
  end

  defp handle_handshake_mode(mode, sock, req_mtu, handshake_mode, opts, notify)
       when handshake_mode == :ok or
              (is_tuple(handshake_mode) and elem(handshake_mode, 0) == :coalesce_after_handshake) do
    server_ip = Keyword.get(opts, :server_ip, @default_server_ip)
    rsd_port = Keyword.get(opts, :rsd_port, @default_rsd_port)
    server_mtu = Keyword.get(opts, :server_mtu, @default_server_mtu)
    server_handler = Keyword.get(opts, :server_handler, &echo_server/1)
    extra_services = Keyword.get(opts, :extra_services, [])

    resp_json =
      JSON.encode!(%{
        "type" => "serverHandshakeResponse",
        "clientParameters" => %{
          "address" => Keyword.get(opts, :client_address, @default_client_addr),
          "netmask" => Keyword.get(opts, :netmask, @default_netmask),
          "mtu" => server_mtu
        },
        "serverAddress" => Keyword.get(opts, :server_address, @default_server_addr),
        "serverRSDPort" => rsd_port
      })

    {:ok, resp_frame} = CDTunnel.encode_raw(resp_json)

    initial_payload =
      case handshake_mode do
        {:coalesce_after_handshake, trailing} -> <<resp_frame::binary, trailing::binary>>
        :ok -> resp_frame
      end

    link_ref = make_ref()
    mtu = min(req_mtu, server_mtu)

    {:ok, device_stack} =
      SmolNet.start_stack(
        egress: {self(), link_ref},
        addresses: [{server_ip, 64}],
        mtu: mtu,
        link_down: :stop
      )

    listeners =
      [{rsd_port, server_handler} | Enum.to_list(extra_services)]
      |> Enum.map(&start_service_listener(device_stack, server_ip, &1))

    try do
      run_proxy_session(mode, sock, initial_payload, device_stack, link_ref, notify)
    after
      Enum.each(listeners, &stop_service_listener/1)
      safe_stop_device_stack(device_stack)
    end
  end

  defp start_service_listener(device_stack, server_ip, {port, handler}) do
    {:ok, listen_sock} =
      :gen_tcp.listen(port, [
        {:tcp_module, SmolNet.Inet6.Tcp},
        {:smolnet_stack, device_stack},
        :inet6,
        :binary,
        {:ip, server_ip},
        active: false,
        packet: :raw
      ])

    acceptor =
      spawn_link(fn ->
        accept_loop(listen_sock, handler)
      end)

    {listen_sock, acceptor}
  end

  defp stop_service_listener({listen_sock, acceptor}) do
    Process.unlink(acceptor)
    Process.exit(acceptor, :kill)
    _ = :gen_tcp.close(listen_sock)
    :ok
  end

  defp run_proxy_session(mode, sock, initial_payload, device_stack, link_ref, notify) do
    with :ok <- send_raw(mode, sock, initial_payload),
         _ = maybe_notify(notify, {:proxy_started, self(), device_stack}),
         :ok <- setopts_raw(mode, sock, active: :once) do
      reason = proxy_pump(mode, sock, device_stack, link_ref, <<>>, notify)
      maybe_notify(notify, {:proxy_closed, reason})
      :ok
    else
      {:error, reason} ->
        maybe_notify(notify, {:proxy_closed, reason})
        :ok
    end
  end

  defp maybe_notify(nil, _msg), do: :ok
  defp maybe_notify(notify, msg), do: send(notify, msg)

  defp safe_stop_device_stack(device_stack) do
    _ = SmolNet.stop_stack(device_stack)
    :ok
  catch
    :exit, _ -> :ok
  end

  defp send_bad_handshake(mode, sock, opts, client_override) do
    client_params =
      Map.merge(
        %{
          "address" => Keyword.get(opts, :client_address, @default_client_addr),
          "netmask" => Keyword.get(opts, :netmask, @default_netmask),
          "mtu" => Keyword.get(opts, :server_mtu, @default_server_mtu)
        },
        client_override
      )

    resp =
      JSON.encode!(%{
        "type" => "serverHandshakeResponse",
        "clientParameters" => client_params,
        "serverAddress" => Keyword.get(opts, :server_address, @default_server_addr),
        "serverRSDPort" => Keyword.get(opts, :rsd_port, @default_rsd_port)
      })

    {:ok, frame} = CDTunnel.encode_raw(resp)
    _ = send_raw(mode, sock, frame)
  end

  defp recv_client_handshake(mode, sock) do
    with {:ok, <<"CDTunnel", req_len::unsigned-big-16>>} <- recv_exact(mode, sock, 10),
         {:ok, req_json} <- recv_exact(mode, sock, req_len),
         {:ok, %{"type" => "clientHandshakeRequest", "mtu" => req_mtu}} <- JSON.decode(req_json) do
      {:ok, req_mtu}
    end
  end

  defp proxy_pump(mode, sock, stack, link_ref, ipv6_buf, notify) do
    receive do
      :force_close ->
        :force_closed

      {:inject_raw, raw_bytes} ->
        case send_raw(mode, sock, raw_bytes) do
          :ok -> proxy_pump(mode, sock, stack, link_ref, ipv6_buf, notify)
          {:error, reason} -> {:send_error, reason}
        end

      {:smol_stack, ^link_ref, :egress, packets} ->
        case send_raw(mode, sock, IO.iodata_to_binary(packets)) do
          :ok -> proxy_pump(mode, sock, stack, link_ref, ipv6_buf, notify)
          {:error, reason} -> {:send_error, reason}
        end

      {^mode, ^sock, chunk} ->
        case IPv6Frame.feed(ipv6_buf, chunk) do
          {:ok, packets, next_buf} ->
            Enum.each(packets, &SmolNet.ingress(stack, &1))

            case setopts_raw(mode, sock, active: :once) do
              :ok -> proxy_pump(mode, sock, stack, link_ref, next_buf, notify)
              {:error, reason} -> {:setopts_error, reason}
            end

          {:error, _, _} ->
            :bad_ipv6_frame
        end

      {:tcp_closed, ^sock} when mode == :tcp ->
        :peer_closed

      {:ssl_closed, ^sock} when mode == :ssl ->
        :peer_closed

      {:tcp_error, ^sock, reason} when mode == :tcp ->
        {:peer_error, reason}

      {:ssl_error, ^sock, reason} when mode == :ssl ->
        {:peer_error, reason}
    end
  end

  defp accept_loop(listen_sock, server_handler) do
    case :gen_tcp.accept(listen_sock, 10_000) do
      {:ok, client} ->
        pid =
          spawn(fn ->
            receive do
              :go -> :ok
            end

            try do
              server_handler.(client)
            after
              _ = :gen_tcp.close(client)
            end
          end)

        :ok = :gen_tcp.controlling_process(client, pid)
        send(pid, :go)
        accept_loop(listen_sock, server_handler)

      {:error, _} ->
        :ok
    end
  end

  defp echo_server(sock) do
    case :gen_tcp.recv(sock, 0, 5_000) do
      {:ok, data} ->
        case :gen_tcp.send(sock, data) do
          :ok -> echo_server(sock)
          {:error, _} -> :ok
        end

      {:error, _} ->
        :ok
    end
  end

  defp recv_exact(_mode, _sock, 0), do: {:ok, <<>>}
  defp recv_exact(:tcp, sock, len), do: :gen_tcp.recv(sock, len, 5_000)
  defp recv_exact(:ssl, sock, len), do: :ssl.recv(sock, len, 5_000)

  defp send_raw(:tcp, sock, data), do: :gen_tcp.send(sock, data)
  defp send_raw(:ssl, sock, data), do: :ssl.send(sock, data)

  defp setopts_raw(:tcp, sock, opts), do: :inet.setopts(sock, opts)
  defp setopts_raw(:ssl, sock, opts), do: :ssl.setopts(sock, opts)
end
