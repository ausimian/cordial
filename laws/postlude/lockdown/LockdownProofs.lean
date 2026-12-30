module

public import Lynx
public import Elixir.Map
public import Elixir.Cordial.Error
public import Elixir.Cordial.Machine.Lockdown
public import Elixir.Cordial.MachineLawsTest

@[expose] public section

namespace LockdownProofs

set_option linter.unusedSimpArgs false

/-- Unfolds one call of a large machine function whose arguments are closed
terms, then normalises. Unfolding them all at once with `simp` also expands
calls on states that are still bound variables, which does not terminate
within the heartbeat limit. -/
macro "lockdown_step" : tactic =>
  `(tactic|
    ((first
        | rw [Elixir.Cordial.Machine.Lockdown.«step/2»]
        | rw [Elixir.Cordial.Machine.Lockdown.«dispatch/2»]
        | unfold Elixir.Cordial.Machine.Lockdown.«handle_response/3»);
     simp [Elixir.Cordial.Machine.Lockdown.«fail_and_close/2»,
       Elixir.Cordial.Machine.Lockdown.«closed/1»,
       Elixir.Cordial.Machine.Lockdown.«unauthenticated/1»,
       Elixir.Cordial.Machine.Lockdown.«base_request/1»,
       Elixir.Cordial.Machine.Lockdown.«maybe_put/3»,
       Elixir.Cordial.Error.«new/1», Elixir.Cordial.Error.«new/2»,
       Elixir.Map.«get/2», Elixir.Map.«get/3»,
       Erlang.maps.«put/3», Erlang.maps.«update/3»,
       Erlang.erlang.«/=/2», Erlang.erlang.«==/2»,
       Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.binary_compareExact_eq]))

theorem unauthenticated_requests_never_send (service : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«unauthenticated_requests_never_send:requires/1»
        service = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«unauthenticated_requests_never_send:ensures/1»
      service = .ok Lynx.Term.true := by
  cases service <;>
    simp [Elixir.Cordial.MachineLawsTest.«unauthenticated_requests_never_send:requires/1»,
      Erlang.erlang.«is_binary/1»] at requires
  rename_i bytes trailing valid
  rcases trailing with ⟨t, ht⟩
  cases t with
  | zero =>
    (simp [Elixir.Cordial.MachineLawsTest.«unauthenticated_requests_never_send:ensures/1»,
        Elixir.Cordial.Machine.Lockdown.«new/0»]
     repeat lockdown_step)
  | succ _ => simp at requires

theorem start_service_port_range (port : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«start_service_port_range:requires/1»
        port = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«start_service_port_range:ensures/1»
      port = .ok Lynx.Term.true := by
  cases port <;>
    simp [Elixir.Cordial.MachineLawsTest.«start_service_port_range:requires/1»] at requires
  rename_i n
  by_cases lo : 1 ≤ n <;> by_cases hi : n ≤ 65535 <;>
    (simp [Elixir.Cordial.MachineLawsTest.«start_service_port_range:ensures/1»,
        Elixir.Cordial.Machine.Lockdown.«new/0»]
     repeat lockdown_step
     try simp [lo, hi, Lynx.Except.tryWith])

theorem ssl_upgrade_blocks_cleartext_sends (host_id buid pair_record sid service : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«ssl_upgrade_blocks_cleartext_sends:requires/5»
        host_id buid pair_record sid service = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«ssl_upgrade_blocks_cleartext_sends:ensures/5»
      host_id buid pair_record sid service = .ok Lynx.Term.true := by
  cases sid <;>
    simp [Elixir.Cordial.MachineLawsTest.«ssl_upgrade_blocks_cleartext_sends:requires/5»,
      Erlang.erlang.«is_binary/1»] at requires
  rename_i bytes trailing valid
  rcases trailing with ⟨t, ht⟩
  cases t with
  | zero =>
    (simp [Elixir.Cordial.MachineLawsTest.«ssl_upgrade_blocks_cleartext_sends:ensures/5»,
        Elixir.Cordial.Machine.Lockdown.«new/0»]
     repeat lockdown_step)
  | succ _ => simp at requires

theorem tls_failure_fails_the_request_and_closes (host_id buid pair_record sid reason : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«tls_failure_fails_the_request_and_closes:requires/5»
        host_id buid pair_record sid reason = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«tls_failure_fails_the_request_and_closes:ensures/5»
      host_id buid pair_record sid reason = .ok Lynx.Term.true := by
  cases sid <;>
    simp [Elixir.Cordial.MachineLawsTest.«tls_failure_fails_the_request_and_closes:requires/5»,
      Erlang.erlang.«is_binary/1»] at requires
  rename_i bytes trailing valid
  rcases trailing with ⟨t, ht⟩
  cases t with
  | zero =>
    (simp [Elixir.Cordial.MachineLawsTest.«tls_failure_fails_the_request_and_closes:ensures/5»,
        Elixir.Cordial.Machine.Lockdown.«new/0»]
     repeat lockdown_step)
  | succ _ => simp at requires

theorem rejected_start_session_stays_usable (host_id buid pair_record err : Lynx.Term) :
    Elixir.Cordial.MachineLawsTest.«rejected_start_session_stays_usable:ensures/4»
      host_id buid pair_record err = .ok Lynx.Term.true := by
  (simp [Elixir.Cordial.MachineLawsTest.«rejected_start_session_stays_usable:ensures/4»,
      Elixir.Cordial.Machine.Lockdown.«new/0»]
   repeat lockdown_step)

theorem stop_session_sends_exact_session_id (sid : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«stop_session_sends_exact_session_id:requires/1»
        sid = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«stop_session_sends_exact_session_id:ensures/1»
      sid = .ok Lynx.Term.true := by
  cases sid <;>
    simp [Elixir.Cordial.MachineLawsTest.«stop_session_sends_exact_session_id:requires/1»,
      Erlang.erlang.«is_binary/1»] at requires
  rename_i bytes trailing valid
  rcases trailing with ⟨t, ht⟩
  cases t with
  | zero =>
    (simp [Elixir.Cordial.MachineLawsTest.«stop_session_sends_exact_session_id:ensures/1»,
        Elixir.Cordial.Machine.Lockdown.«new/0»]
     repeat lockdown_step)
  | succ _ => simp at requires

theorem stop_session_reply_always_closes (sid ssl err : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«stop_session_reply_always_closes:requires/3»
        sid ssl err = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«stop_session_reply_always_closes:ensures/3»
      sid ssl err = .ok Lynx.Term.true := by
  cases sid <;>
    simp [Elixir.Cordial.MachineLawsTest.«stop_session_reply_always_closes:requires/3»,
      Erlang.erlang.«is_binary/1»] at requires
  rename_i bytes trailing valid
  rcases trailing with ⟨t, ht⟩
  cases t with
  | zero =>
    (simp [Elixir.Cordial.MachineLawsTest.«stop_session_reply_always_closes:ensures/3»,
        Elixir.Cordial.Machine.Lockdown.«new/0»]
     repeat lockdown_step)
  | succ _ => simp at requires

theorem timeout_in_flight_closes (sid ssl : Lynx.Term) :
    Elixir.Cordial.MachineLawsTest.«timeout_in_flight_closes:ensures/2»
      sid ssl = .ok Lynx.Term.true := by
  (simp [Elixir.Cordial.MachineLawsTest.«timeout_in_flight_closes:ensures/2»,
      Elixir.Cordial.Machine.Lockdown.«new/0»]
   repeat lockdown_step)

end LockdownProofs
