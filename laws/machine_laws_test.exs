defmodule Cordial.MachineLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Cordial.{Device, Error}
  alias Cordial.Machine.{DeviceRegistry, Lockdown, Syslog}

  laws "Machine.DeviceRegistry" do
    postlude "postlude/device_registry"

    law attach_then_get(id, udid),
      requires: is_integer(id) and is_binary(udid),
      ensures:
        (
          dev = %Device{id: id, udid: udid, connection_type: :usb}
          reg = DeviceRegistry.attach(DeviceRegistry.new(), dev)
          DeviceRegistry.get(reg, id) === {:ok, dev}
        ),
      proof: ~LEAN"""
      exact DeviceRegistryProofs.attach_then_get id udid requires
      """

    law attach_then_detach(id, udid),
      requires: is_integer(id) and is_binary(udid),
      ensures:
        (
          dev = %Device{id: id, udid: udid, connection_type: :usb}
          reg = DeviceRegistry.attach(DeviceRegistry.new(), dev)
          {removed, reg2} = DeviceRegistry.detach(reg, id)
          removed === dev and DeviceRegistry.get(reg2, id) === :error
        ),
      proof: ~LEAN"""
      exact DeviceRegistryProofs.attach_then_detach id udid requires
      """
  end

  laws "Machine.Lockdown" do
    postlude "postlude/lockdown"

    law unauthenticated_start_service_never_sends(caller, service),
      requires: is_binary(service),
      ensures:
        (
          m = Lockdown.new()
          {m2, actions} = Lockdown.step(m, {:call, caller, {:start_service, service}})

          m2.phase === :connected and m2.pending === nil and m2.queue === [] and
            actions === [{:reply, caller, {:error, Error.new(:not_authenticated)}}]
        ),
      proof: ~LEAN"""
      exact LockdownProofs.unauthenticated_start_service_never_sends caller service requires
      """

    law expire_unsent_restores_phase(caller),
      ensures:
        (
          connected = Lockdown.new()
          active = %Lockdown{phase: :session_active, session_id: "sid", ssl_enabled?: true}

          {starting, _} =
            Lockdown.step(connected, {:call, caller, {:start_session, "h", "b", nil}})

          {stopping, _} = Lockdown.step(active, {:call, caller, :stop_session})
          {querying, _} = Lockdown.step(active, {:call, caller, :query_type})
          reply = [{:reply, caller, {:error, Error.new(:timeout)}}]

          Lockdown.expire_unsent(starting) === {connected, reply} and
            Lockdown.expire_unsent(stopping) === {active, reply} and
            Lockdown.expire_unsent(querying) === {active, reply}
        ),
      proof: ~LEAN"""
      simp [Elixir.Cordial.MachineLawsTest.«expire_unsent_restores_phase:ensures/1»,
        Elixir.Cordial.Machine.Lockdown.«new/0»,
        Elixir.Cordial.Machine.Lockdown.«step/2»,
        Elixir.Cordial.Machine.Lockdown.«dispatch_one/3»,
        Elixir.Cordial.Machine.Lockdown.«base_request/1»,
        Elixir.Cordial.Machine.Lockdown.«expire_unsent/1»,
        Elixir.Cordial.Machine.Lockdown.«drain_queue/3»,
        Elixir.Cordial.Error.«new/1», Elixir.Cordial.Error.«new/2»,
        Erlang.maps.«put/3», Erlang.maps.«update/3», Erlang.erlang.«/=/2»,
        Erlang.lists.«reverse/1», Lynx.Term.getMapKeys, Lynx.Term.mapPut]
      """

    law start_service_port_range(caller, port),
      requires: is_integer(port),
      ensures:
        (
          active = %Lockdown{phase: :session_active, session_id: "sid"}
          {pending, _} = Lockdown.step(active, {:call, caller, {:start_service, "svc"}})
          {next, actions} = Lockdown.step(pending, {:frame, %{"Port" => port}})

          result =
            if port >= 1 and port <= 65_535 do
              {:ok, %{port: port, ssl?: false}}
            else
              {:error, Error.new(:invalid_frame, :unexpected_lockdown_response)}
            end

          next === active and actions === [{:reply, caller, result}]
        ),
      proof: ~LEAN"""
      exact LockdownProofs.start_service_port_range caller port requires
      """

    law ssl_upgrade_blocks_cleartext_sends(
          from1,
          from2,
          host_id,
          buid,
          pair_record,
          sid,
          service
        ),
        requires: is_binary(sid),
        ensures:
          (
            {m1, _} =
              Lockdown.step(
                Lockdown.new(),
                {:call, from1, {:start_session, host_id, buid, pair_record}}
              )

            {m2, actions2} =
              Lockdown.step(m1, {:frame, %{"SessionID" => sid, "EnableSessionSSL" => true}})

            {m3, actions3} = Lockdown.step(m2, {:call, from2, {:start_service, service}})

            m2.phase === :upgrading_tls and
              actions2 === [{:upgrade_tls, pair_record}] and
              m3.phase === :upgrading_tls and
              actions3 === []
          ),
        proof: ~LEAN"""
        exact LockdownProofs.ssl_upgrade_blocks_cleartext_sends from1 from2 host_id buid pair_record sid service requires
        """

    law tls_failed_notifies_pending_and_queued_caller(
          from1,
          from2,
          host_id,
          buid,
          pair_record,
          sid,
          service,
          reason
        ),
        requires: is_binary(sid),
        ensures:
          (
            {m1, _} =
              Lockdown.step(
                Lockdown.new(),
                {:call, from1, {:start_session, host_id, buid, pair_record}}
              )

            {m2, _} =
              Lockdown.step(m1, {:frame, %{"SessionID" => sid, "EnableSessionSSL" => true}})

            {m3, _} = Lockdown.step(m2, {:call, from2, {:start_service, service}})
            {m4, actions4} = Lockdown.step(m3, {:tls_failed, reason})

            err = Error.new(:tls_failed, reason)

            m4.phase === :closed and m4.pending === nil and m4.queue === [] and
              actions4 === [
                {:reply, from1, {:error, err}},
                {:reply, from2, {:error, err}},
                :close
              ]
          ),
        proof: ~LEAN"""
        exact LockdownProofs.tls_failed_notifies_pending_and_queued_caller from1 from2 host_id buid pair_record sid service reason requires
        """

    law stop_session_sends_exact_session_id(caller, sid),
      requires: is_binary(sid),
      ensures:
        (
          m = %Lockdown{phase: :session_active, session_id: sid, ssl_enabled?: true}
          {m2, actions} = Lockdown.step(m, {:call, caller, :stop_session})

          case actions do
            [{:send, %{"Request" => "StopSession", "SessionID" => ^sid}}] ->
              m2.phase === :stopping and m2.pending === {caller, :stop_session}

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact LockdownProofs.stop_session_sends_exact_session_id caller sid requires
      """
  end

  laws "Machine.Syslog" do
    postlude "postlude/syslog"

    law passive_mode_never_pulls_socket(entry),
      requires: is_binary(entry),
      ensures:
        (
          m = %{Syslog.new(:once) | queue: [entry], socket_armed?: false}
          {:ok, m2, actions} = Syslog.set_active(m, false)
          m2.active === false and m2.socket_armed? === false and actions === []
        ),
      proof: ~LEAN"""
      exact SyslogProofs.passive_mode_never_pulls_socket entry requires
      """

    law once_mode_delivers_single_entry_and_stops_pulling(e1, e2),
      requires: is_binary(e1) and is_binary(e2),
      ensures:
        (
          m = %{Syslog.new(false) | queue: [e1, e2], socket_armed?: false}
          {:ok, m2, actions} = Syslog.set_active(m, :once)

          actions === [{:deliver, e1}] and
            m2.active === false and
            m2.socket_armed? === false and
            m2.queue === [e2]
        ),
      proof: ~LEAN"""
      exact SyslogProofs.once_mode_delivers_single_entry_and_stops_pulling e1 e2 requires
      """

    law integer_credit_emits_passive_on_exhaustion(e1, e2, e3),
      requires: is_binary(e1) and is_binary(e2) and is_binary(e3),
      ensures:
        (
          m = %{Syslog.new(false) | queue: [e1, e2, e3], socket_armed?: false}
          {:ok, m2, actions} = Syslog.set_active(m, 2)

          actions === [{:deliver, e1}, {:deliver, e2}, :notify_passive] and
            m2.active === false and
            m2.socket_armed? === false and
            m2.queue === [e3]
        ),
      proof: ~LEAN"""
      exact SyslogProofs.integer_credit_emits_passive_on_exhaustion e1 e2 e3 requires
      """

    law integer_credit_adds_to_existing_credit(k, n),
      requires: is_integer(k) and k > 0 and is_integer(n) and n > 0,
      ensures:
        (
          {m1, _} = Syslog.init(Syslog.new(k))
          {:ok, m2, actions} = Syslog.set_active(m1, n)
          m2.active === k + n and m2.socket_armed? === true and actions === []
        ),
      proof: ~LEAN"""
      exact SyslogProofs.integer_credit_adds_to_existing_credit k n requires
      """

    law integer_credit_replaces_once_mode(n),
      requires: is_integer(n) and n > 0,
      ensures:
        (
          {m1, _} = Syslog.init(Syslog.new(:once))
          {:ok, m2, actions} = Syslog.set_active(m1, n)
          m2.active === n and m2.socket_armed? === true and actions === []
        ),
      proof: ~LEAN"""
      exact SyslogProofs.integer_credit_replaces_once_mode n requires
      """
  end
end
