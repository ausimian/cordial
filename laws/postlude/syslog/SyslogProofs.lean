module

public import Lynx
public import Erlang.lists
public import Elixir.Cordial.Wire.Buffer
public import Elixir.Cordial.Machine.Syslog
public import Elixir.Cordial.MachineLawsTest

@[expose] public section

namespace SyslogProofs

theorem passive_mode_never_pulls_socket (entry : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«passive_mode_never_pulls_socket:requires/1»
        entry = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«passive_mode_never_pulls_socket:ensures/1»
      entry = .ok Lynx.Term.true := by
  cases entry <;>
    simp [Elixir.Cordial.MachineLawsTest.«passive_mode_never_pulls_socket:requires/1»,
      Erlang.erlang.«is_binary/1»] at requires
  rename_i bytes trailing valid
  rcases trailing with ⟨t, ht⟩
  cases t with
  | zero => rfl
  | succ _ => simp at requires

theorem once_mode_delivers_single_entry_and_stops_pulling (e1 e2 : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«once_mode_delivers_single_entry_and_stops_pulling:requires/2»
        e1 e2 = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«once_mode_delivers_single_entry_and_stops_pulling:ensures/2»
      e1 e2 = .ok Lynx.Term.true := by
  cases e1 <;>
    simp [Elixir.Cordial.MachineLawsTest.«once_mode_delivers_single_entry_and_stops_pulling:requires/2»,
      Erlang.erlang.«is_binary/1»] at requires
  rename_i b1 t1 v1
  rcases t1 with ⟨n1, hn1⟩
  cases n1 with
  | zero =>
    cases e2 <;> simp at requires
    rename_i b2 t2 v2
    rcases t2 with ⟨n2, hn2⟩
    cases n2 with
    | zero =>
      simp [Elixir.Cordial.MachineLawsTest.«once_mode_delivers_single_entry_and_stops_pulling:ensures/2»,
        Elixir.Cordial.Machine.Syslog.«new/1»,
        Elixir.Cordial.Machine.Syslog.«new/2»,
        Elixir.Cordial.Machine.Syslog.«normalize_initial_active/1»,
        Elixir.Cordial.Machine.Syslog.«set_active/2»,
        Elixir.Cordial.Machine.Syslog.«flush/2»,
        Elixir.Cordial.Machine.Syslog.«drain_entries/3»,
        Elixir.Cordial.Machine.Syslog.«has_credit?/1»,
        Elixir.Cordial.Wire.Buffer.«new/2»,
        Erlang.maps.«update/3», Erlang.erlang.«==/2»,
        Erlang.lists.«reverse/1»,
        Lynx.Term.getMapKeys, Lynx.Term.mapPut]
    | succ _ => simp at requires
  | succ _ => simp at requires

theorem integer_credit_emits_passive_on_exhaustion (e1 e2 e3 : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«integer_credit_emits_passive_on_exhaustion:requires/3»
        e1 e2 e3 = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«integer_credit_emits_passive_on_exhaustion:ensures/3»
      e1 e2 e3 = .ok Lynx.Term.true := by
  cases e1 <;>
    simp [Elixir.Cordial.MachineLawsTest.«integer_credit_emits_passive_on_exhaustion:requires/3»,
      Erlang.erlang.«is_binary/1»] at requires
  rename_i b1 t1 v1
  rcases t1 with ⟨n1, hn1⟩
  cases n1 with
  | zero =>
    cases e2 <;> simp at requires
    rename_i b2 t2 v2
    rcases t2 with ⟨n2, hn2⟩
    cases n2 with
    | zero =>
      cases e3 <;> simp at requires
      rename_i b3 t3 v3
      rcases t3 with ⟨n3, hn3⟩
      cases n3 with
      | zero =>
        simp [Elixir.Cordial.MachineLawsTest.«integer_credit_emits_passive_on_exhaustion:ensures/3»,
          Elixir.Cordial.Machine.Syslog.«new/1»,
          Elixir.Cordial.Machine.Syslog.«new/2»,
          Elixir.Cordial.Machine.Syslog.«normalize_initial_active/1»,
          Elixir.Cordial.Machine.Syslog.«set_active/2»,
          Elixir.Cordial.Machine.Syslog.«flush/2»,
          Elixir.Cordial.Machine.Syslog.«drain_entries/3»,
          Elixir.Cordial.Machine.Syslog.«has_credit?/1»,
          Elixir.Cordial.Wire.Buffer.«new/2»,
          Erlang.maps.«update/3», Erlang.erlang.«==/2»,
          Erlang.lists.«reverse/1», Erlang.lists.«reverse/2»,
          Lynx.Term.getMapKeys, Lynx.Term.mapPut]
      | succ _ => simp at requires
    | succ _ => simp at requires
  | succ _ => simp at requires

end SyslogProofs
