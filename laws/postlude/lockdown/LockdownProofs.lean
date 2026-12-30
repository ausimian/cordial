module

public import Lynx
public import Erlang.lists
public import Elixir.Map
public import Elixir.Cordial.Error
public import Elixir.Cordial.Machine.Lockdown
public import Elixir.Cordial.MachineLawsTest

@[expose] public section

namespace LockdownProofs

theorem unauthenticated_start_service_never_sends (from_ service : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«unauthenticated_start_service_never_sends:requires/2»
        from_ service = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«unauthenticated_start_service_never_sends:ensures/2»
      from_ service = .ok Lynx.Term.true := by
  cases service <;>
    simp [Elixir.Cordial.MachineLawsTest.«unauthenticated_start_service_never_sends:requires/2»,
      Erlang.erlang.«is_binary/1»] at requires
  rename_i bytes trailing valid
  rcases trailing with ⟨t, ht⟩
  cases t with
  | zero =>
    simp [Elixir.Cordial.MachineLawsTest.«unauthenticated_start_service_never_sends:ensures/2»,
      Elixir.Cordial.Machine.Lockdown.«new/0»,
      Elixir.Cordial.Machine.Lockdown.«step/2»,
      Elixir.Cordial.Machine.Lockdown.«dispatch_one/3»,
      Elixir.Cordial.Machine.Lockdown.«drain_queue/3»,
      Elixir.Cordial.Error.«new/1»,
      Elixir.Cordial.Error.«new/2»,
      Erlang.maps.«update/3», Erlang.erlang.«/=/2»,
      Erlang.lists.«reverse/1»,
      Lynx.Term.getMapKeys, Lynx.Term.mapPut]
  | succ _ => simp at requires

theorem start_service_port_range (caller port : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«start_service_port_range:requires/2»
        caller port = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«start_service_port_range:ensures/2»
      caller port = .ok Lynx.Term.true := by
  cases port <;>
    simp [Elixir.Cordial.MachineLawsTest.«start_service_port_range:requires/2»] at requires
  rename_i n
  by_cases lo : 1 ≤ n <;> by_cases hi : n ≤ 65535 <;>
    simp [Elixir.Cordial.MachineLawsTest.«start_service_port_range:ensures/2»,
      Elixir.Cordial.Machine.Lockdown.«step/2»,
      Elixir.Cordial.Machine.Lockdown.«dispatch_one/3»,
      Elixir.Cordial.Machine.Lockdown.«base_request/1»,
      Elixir.Cordial.Machine.Lockdown.«handle_response/4»,
      Elixir.Cordial.Machine.Lockdown.«drain_queue/3»,
      Elixir.Cordial.Error.«new/2»,
      Elixir.Map.«get/2», Elixir.Map.«get/3»,
      Erlang.maps.«put/3», Erlang.maps.«update/3»,
      Erlang.erlang.«/=/2», Erlang.erlang.«==/2»,
      Erlang.lists.«reverse/1», Lynx.Term.getMapKeys, Lynx.Term.mapPut,
      Lynx.Term.binary_compareExact_eq, lo, hi]

theorem ssl_upgrade_blocks_cleartext_sends
    (from1 from2 host_id buid pair_record sid service : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«ssl_upgrade_blocks_cleartext_sends:requires/7»
        from1 from2 host_id buid pair_record sid service = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«ssl_upgrade_blocks_cleartext_sends:ensures/7»
      from1 from2 host_id buid pair_record sid service = .ok Lynx.Term.true := by
  cases sid <;>
    simp [Elixir.Cordial.MachineLawsTest.«ssl_upgrade_blocks_cleartext_sends:requires/7»,
      Erlang.erlang.«is_binary/1»] at requires
  rename_i bytes trailing valid
  rcases trailing with ⟨t, ht⟩
  cases t with
  | zero =>
    simp [Elixir.Cordial.MachineLawsTest.«ssl_upgrade_blocks_cleartext_sends:ensures/7»,
      Elixir.Cordial.Machine.Lockdown.«new/0»,
      Elixir.Cordial.Machine.Lockdown.«step/2»,
      Elixir.Cordial.Machine.Lockdown.«dispatch_one/3»,
      Elixir.Cordial.Machine.Lockdown.«base_request/1»,
      Elixir.Cordial.Machine.Lockdown.«handle_response/4»,
      Elixir.Cordial.Machine.Lockdown.«append/2»,
      Elixir.Map.«get/2», Elixir.Map.«get/3»,
      Erlang.maps.«put/3», Erlang.maps.«update/3»,
      Erlang.erlang.«/=/2», Erlang.erlang.«==/2»,
      Lynx.Term.getMapKeys, Lynx.Term.mapPut,
      Lynx.Term.binary_compareExact_eq]
  | succ _ => simp at requires

theorem tls_failed_notifies_pending_and_queued_caller
    (from1 from2 host_id buid pair_record sid service reason : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«tls_failed_notifies_pending_and_queued_caller:requires/8»
        from1 from2 host_id buid pair_record sid service reason = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«tls_failed_notifies_pending_and_queued_caller:ensures/8»
      from1 from2 host_id buid pair_record sid service reason = .ok Lynx.Term.true := by
  cases sid <;>
    simp [Elixir.Cordial.MachineLawsTest.«tls_failed_notifies_pending_and_queued_caller:requires/8»,
      Erlang.erlang.«is_binary/1»] at requires
  rename_i bytes trailing valid
  rcases trailing with ⟨t, ht⟩
  cases t with
  | zero =>
    simp [Elixir.Cordial.MachineLawsTest.«tls_failed_notifies_pending_and_queued_caller:ensures/8»,
      Elixir.Cordial.Machine.Lockdown.«new/0»,
      Elixir.Cordial.Machine.Lockdown.«step/2»,
      Elixir.Cordial.Machine.Lockdown.«dispatch_one/3»,
      Elixir.Cordial.Machine.Lockdown.«base_request/1»,
      Elixir.Cordial.Machine.Lockdown.«handle_response/4»,
      Elixir.Cordial.Machine.Lockdown.«fail_all_and_close/2»,
      Elixir.Cordial.Machine.Lockdown.«fail_queue/2»,
      Elixir.Cordial.Machine.Lockdown.«append/2»,
      Elixir.Cordial.Machine.Lockdown.«append_list/2»,
      Elixir.Cordial.Error.«new/2»,
      Elixir.Map.«get/2», Elixir.Map.«get/3»,
      Erlang.maps.«put/3», Erlang.maps.«update/3»,
      Erlang.erlang.«/=/2», Erlang.erlang.«==/2»,
      Lynx.Term.getMapKeys, Lynx.Term.mapPut,
      Lynx.Term.binary_compareExact_eq]
  | succ _ => simp at requires

theorem stop_session_sends_exact_session_id (from_ sid : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«stop_session_sends_exact_session_id:requires/2»
        from_ sid = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«stop_session_sends_exact_session_id:ensures/2»
      from_ sid = .ok Lynx.Term.true := by
  cases sid <;>
    simp [Elixir.Cordial.MachineLawsTest.«stop_session_sends_exact_session_id:requires/2»,
      Erlang.erlang.«is_binary/1»] at requires
  rename_i bytes trailing valid
  rcases trailing with ⟨t, ht⟩
  cases t with
  | zero =>
    simp [Elixir.Cordial.MachineLawsTest.«stop_session_sends_exact_session_id:ensures/2»,
      Elixir.Cordial.Machine.Lockdown.«step/2»,
      Elixir.Cordial.Machine.Lockdown.«dispatch_one/3»,
      Elixir.Cordial.Machine.Lockdown.«base_request/1»,
      Erlang.maps.«put/3», Erlang.maps.«update/3», Erlang.erlang.«/=/2»,
      Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.binary_compareExact_eq]
  | succ _ => simp at requires

end LockdownProofs
