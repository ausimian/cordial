defmodule Cordial.Transport.SocketDnsTest do
  use ExUnit.Case, async: false

  alias Cordial.Error
  alias Cordial.Transport.Socket

  @ipv4_loopback {127, 0, 0, 1}
  @ipv6_loopback {0, 0, 0, 0, 0, 0, 0, 1}

  defp with_file_hosts(hosts) do
    old_lookup = :inet_db.res_option(:lookup)

    prior_entries =
      for {ip, _names} <- hosts do
        family = if tuple_size(ip) == 4, do: :inet, else: :inet6

        existing =
          case :ets.lookup(:inet_hosts_byaddr, {family, ip}) do
            [{{^family, ^ip}, names}] -> names
            _ -> nil
          end

        {ip, existing}
      end

    :inet_db.set_lookup([:file])
    for {ip, names} <- hosts, do: :inet_db.add_host(ip, names)

    on_exit(fn ->
      restore_file_hosts(prior_entries, old_lookup)
    end)
  end

  defp restore_file_hosts(prior_entries, old_lookup) do
    for {ip, existing} <- prior_entries do
      :inet_db.del_host(ip)
      if existing, do: :inet_db.add_host(ip, existing)
    end

    :inet_db.set_lookup(old_lookup)
  end

  defp with_tcp_module(mod) do
    old_mod = :inet_db.tcp_module()
    :inet_db.set_tcp_module(mod)
    on_exit(fn -> :inet_db.set_tcp_module(old_mod) end)
  end

  defp listen_ipv6 do
    case :gen_tcp.listen(0, [
           :binary,
           :inet6,
           {:ip, @ipv6_loopback},
           {:ipv6_v6only, true},
           {:active, false},
           {:packet, :raw}
         ]) do
      {:ok, listen} ->
        on_exit(fn -> :gen_tcp.close(listen) end)
        {:ok, port} = :inet.port(listen)
        {:ok, listen, port}

      {:error, reason} ->
        {:error, reason}
    end
  end

  defp closed_port(family, ip) do
    opts =
      case family do
        :inet -> [:binary, :inet, {:ip, ip}]
        :inet6 -> [:binary, :inet6, {:ip, ip}, {:ipv6_v6only, true}]
      end

    with {:ok, listen} <- :gen_tcp.listen(0, opts) do
      {:ok, port} = :inet.port(listen)
      :gen_tcp.close(listen)
      {:ok, port}
    end
  end

  describe "TCP DNS hostname resolution" do
    test "connects to IPv6-only DNS hostnames (string, charlist, finite timeout, and :infinity)" do
      case listen_ipv6() do
        {:ok, listen, port} ->
          with_file_hosts([{@ipv6_loopback, [~c"ipv6-only.cordial.test"]}])

          assert {:error, :nxdomain} == :inet.getaddrs(~c"ipv6-only.cordial.test", :inet)
          assert {:ok, [@ipv6_loopback]} == :inet.getaddrs(~c"ipv6-only.cordial.test", :inet6)

          server =
            Task.async(fn ->
              for _ <- 1..3 do
                {:ok, peer} = :gen_tcp.accept(listen, 5_000)
                {:ok, "v6"} = :gen_tcp.recv(peer, 2, 5_000)
                :ok = :gen_tcp.send(peer, "ok")
                :gen_tcp.close(peer)
              end
            end)

          cases = [
            {"ipv6-only.cordial.test", []},
            {~c"ipv6-only.cordial.test", [timeout: 5_000]},
            {"ipv6-only.cordial.test", [timeout: :infinity]}
          ]

          for {host, opts} <- cases do
            assert {:ok, %Socket{mode: :tcp, socket: raw_sock} = sock} =
                     Socket.connect({:tcp, host, port}, opts)

            assert {:ok, sock_opts} = :inet.getopts(raw_sock, [:mode, :active, :packet])
            assert Keyword.fetch!(sock_opts, :mode) == :binary
            assert Keyword.fetch!(sock_opts, :active) == false
            assert Keyword.fetch!(sock_opts, :packet) in [:raw, 0]

            assert :ok == Socket.send(sock, "v6")
            assert {:ok, "ok"} == Socket.recv(sock, 2, 5_000)
            assert :ok == Socket.close(sock)
          end

          Task.await(server, 5_000)

        {:error, _no_ipv6} ->
          :ok
      end
    end

    test "falls back to IPv6 for dual-stack hostnames when IPv4 cannot connect" do
      case listen_ipv6() do
        {:ok, listen, port} ->
          with_file_hosts([
            {@ipv4_loopback, [~c"dual.cordial.test"]},
            {@ipv6_loopback, [~c"dual.cordial.test"]}
          ])

          assert {:error, %Error{reason: :transport_error, detail: :econnrefused}} =
                   Socket.connect({:tcp, @ipv4_loopback, port})

          server =
            Task.async(fn ->
              {:ok, peer} = :gen_tcp.accept(listen, 5_000)
              {:ok, "hi"} = :gen_tcp.recv(peer, 2, 5_000)
              :ok = :gen_tcp.send(peer, "ok")
              :gen_tcp.close(peer)
            end)

          assert {:ok, %Socket{mode: :tcp} = sock} =
                   Socket.connect({:tcp, "dual.cordial.test", port})

          assert :ok == Socket.send(sock, "hi")
          assert {:ok, "ok"} == Socket.recv(sock, 2, 5_000)
          assert :ok == Socket.close(sock)

          Task.await(server, 5_000)

        {:error, _no_ipv6} ->
          :ok
      end
    end

    test "honors :inet6_tcp VM tcp_module and falls back to IPv4" do
      with_tcp_module(:inet6_tcp)

      with_file_hosts([
        {@ipv4_loopback, [~c"dual.cordial.test", ~c"ipv4-only.cordial.test"]},
        {@ipv6_loopback, [~c"dual.cordial.test"]}
      ])

      case listen_ipv6() do
        {:ok, v6_listen, port} ->
          v4_opts = [:binary, :inet, {:ip, @ipv4_loopback}, {:active, false}, {:packet, :raw}]

          case :gen_tcp.listen(port, v4_opts) do
            {:ok, v4_listen} ->
              on_exit(fn -> :gen_tcp.close(v4_listen) end)

              v6_server =
                Task.async(fn ->
                  {:ok, peer} = :gen_tcp.accept(v6_listen, 5_000)
                  :ok = :gen_tcp.send(peer, "v6")
                  :gen_tcp.close(peer)
                end)

              assert {:ok, %Socket{mode: :tcp} = sock} =
                       Socket.connect({:tcp, "dual.cordial.test", port})

              assert {:ok, "v6"} == Socket.recv(sock, 2, 5_000)
              assert :ok == Socket.close(sock)
              Task.await(v6_server, 5_000)

            {:error, _port_busy} ->
              :ok
          end

        {:error, _no_ipv6} ->
          :ok
      end

      {:ok, v4_listen} =
        :gen_tcp.listen(0, [
          :binary,
          :inet,
          {:ip, @ipv4_loopback},
          {:active, false},
          {:packet, :raw}
        ])

      on_exit(fn -> :gen_tcp.close(v4_listen) end)
      {:ok, v4_port} = :inet.port(v4_listen)

      v4_server =
        Task.async(fn ->
          {:ok, peer} = :gen_tcp.accept(v4_listen, 5_000)
          :ok = :gen_tcp.send(peer, "v4")
          :gen_tcp.close(peer)
        end)

      assert {:ok, %Socket{mode: :tcp} = sock} =
               Socket.connect({:tcp, "ipv4-only.cordial.test", v4_port})

      assert {:ok, "v4"} == Socket.recv(sock, 2, 5_000)
      assert :ok == Socket.close(sock)
      Task.await(v4_server, 5_000)
    end

    test "preserves meaningful connect errors across IPv4-only, IPv6-only, unknown, and zero-timeout connects" do
      with_file_hosts([
        {@ipv4_loopback, [~c"ipv4-only.cordial.test"]},
        {@ipv6_loopback, [~c"ipv6-only.cordial.test"]}
      ])

      {:ok, closed_v4} = closed_port(:inet, @ipv4_loopback)

      assert {:error, %Error{reason: :transport_error, detail: :econnrefused}} =
               Socket.connect({:tcp, "ipv4-only.cordial.test", closed_v4})

      assert {:error, %Error{reason: :transport_error, detail: :nxdomain}} =
               Socket.connect({:tcp, "missing.cordial.invalid", closed_v4})

      assert {:error, %Error{reason: :transport_error, detail: :nxdomain}} =
               Socket.connect({:tcp, "missing.cordial.invalid", closed_v4}, timeout: 0)

      case closed_port(:inet6, @ipv6_loopback) do
        {:ok, closed_v6} ->
          assert {:error, %Error{reason: :transport_error, detail: :econnrefused}} =
                   Socket.connect({:tcp, "ipv6-only.cordial.test", closed_v6})

        {:error, _no_ipv6} ->
          :ok
      end
    end
  end
end
