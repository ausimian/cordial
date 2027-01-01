defmodule Cordial.SyslogSupervisionTest do
  # Mutates Cordial's application supervision tree (stopping and restarting
  # Cordial.Syslog.Supervisor), so this suite must run synchronously after all
  # async tests complete.
  use ExUnit.Case, async: false

  alias Cordial.{Lockdown, Syslog}
  alias Cordial.Test.{MockUsbmuxd, Sync}

  setup_all do
    {:ok, tls: MockUsbmuxd.tls_materials()}
  end

  defp peer_handler(test_pid) do
    fn mode, sock ->
      :ok =
        case mode do
          :tcp -> :inet.setopts(sock, active: true)
          :ssl -> :ssl.setopts(sock, active: true)
        end

      send(test_pid, {:syslog_peer_ready, mode})

      receive do
        {:tcp_closed, ^sock} -> send(test_pid, {:syslog_peer_closed, :tcp})
        {:ssl_closed, ^sock} -> send(test_pid, {:syslog_peer_closed, :ssl})
        {:tcp_error, ^sock, reason} -> send(test_pid, {:syslog_peer_closed, {:tcp, reason}})
        {:ssl_error, ^sock, reason} -> send(test_pid, {:syslog_peer_closed, {:ssl, reason}})
      after
        5_000 -> :ok
      end

      :ok
    end
  end

  test "closes the service channel and exits with redacted :noproc when Cordial.Syslog.Supervisor is stopped",
       %{tls: tls} do
    test_pid = self()
    dev_cfg = %{id: 90, udid: "UDID-SYSLOG-NOPROC", connection_type: "USB"}

    {:ok, mock} =
      MockUsbmuxd.start_link(
        devices: [dev_cfg],
        pair_records: %{"UDID-SYSLOG-NOPROC" => tls.pair_record_map},
        server_ssl_opts: tls.server_ssl_opts,
        lockdown: %{
          services: %{
            "com.apple.syslog_relay" => %{
              port: 53_090,
              ssl?: false,
              handler: peer_handler(test_pid)
            }
          }
        }
      )

    on_exit(fn -> MockUsbmuxd.stop(mock) end)
    ep = MockUsbmuxd.endpoint(mock)

    {:ok, conn} = Lockdown.connect("UDID-SYSLOG-NOPROC", endpoint: ep)
    {:ok, session} = Lockdown.start_session(conn)
    on_exit(fn -> Lockdown.close(session) end)

    on_exit(fn ->
      case Supervisor.restart_child(Cordial.Supervisor, Cordial.Syslog.Supervisor) do
        {:ok, pid} when is_pid(pid) -> :ok
        {:error, :running} -> :ok
      end
    end)

    assert :ok == Supervisor.terminate_child(Cordial.Supervisor, Cordial.Syslog.Supervisor)
    assert Process.whereis(Cordial.Syslog.Supervisor) == nil

    secret_tag = "synthetic-noproc-tag"

    reason = catch_exit(Syslog.open(session, secret_tag))

    assert {:noproc, {DynamicSupervisor, :start_child, [Cordial.Syslog.Supervisor, :redacted]}} =
             reason

    refute inspect(reason) =~ secret_tag
    assert_receive {:syslog_peer_ready, :tcp}, 5_000
    assert_receive {:syslog_peer_closed, :tcp}, 5_000

    stream_reason = catch_exit(Syslog.stream(session))

    assert {:noproc, {DynamicSupervisor, :start_child, [Cordial.Syslog.Supervisor, :redacted]}} =
             stream_reason

    assert_receive {:syslog_peer_ready, :tcp}, 5_000
    assert_receive {:syslog_peer_closed, :tcp}, 5_000
  end

  test "stopping Cordial.Syslog.Supervisor closes running workers and notifies push consumers",
       %{tls: tls} do
    test_pid = self()
    dev_cfg = %{id: 91, udid: "UDID-SYSLOG-SHUTDOWN", connection_type: "USB"}

    {:ok, mock} =
      MockUsbmuxd.start_link(
        devices: [dev_cfg],
        pair_records: %{"UDID-SYSLOG-SHUTDOWN" => tls.pair_record_map},
        server_ssl_opts: tls.server_ssl_opts,
        lockdown: %{
          services: %{
            "com.apple.syslog_relay" => %{
              port: 53_091,
              ssl?: false,
              handler: peer_handler(test_pid)
            }
          }
        }
      )

    on_exit(fn -> MockUsbmuxd.stop(mock) end)
    ep = MockUsbmuxd.endpoint(mock)

    on_exit(fn ->
      case Supervisor.restart_child(Cordial.Supervisor, Cordial.Syslog.Supervisor) do
        {:ok, pid} when is_pid(pid) -> :ok
        {:error, :running} -> :ok
      end
    end)

    tag = make_ref()
    assert {:ok, worker} = Syslog.open("UDID-SYSLOG-SHUTDOWN", tag, endpoint: ep)
    assert_receive {:syslog_peer_ready, :tcp}, 5_000
    mon = Sync.monitor_registered(worker)

    assert :ok == Supervisor.terminate_child(Cordial.Supervisor, Cordial.Syslog.Supervisor)

    assert_receive {^tag, :closed}, 5_000
    assert_receive {:syslog_peer_closed, :tcp}, 5_000
    assert_receive {:DOWN, ^mon, :process, ^worker, :shutdown}, 5_000
  end
end
