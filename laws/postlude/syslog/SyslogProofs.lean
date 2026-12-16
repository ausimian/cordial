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
        Elixir.Cordial.Machine.Syslog.«merge_active/2»,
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
          Elixir.Cordial.Machine.Syslog.«merge_active/2»,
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

theorem integer_credit_adds_to_existing_credit (k n : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«integer_credit_adds_to_existing_credit:requires/2»
        k n = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«integer_credit_adds_to_existing_credit:ensures/2»
      k n = .ok Lynx.Term.true := by
  cases k <;>
    simp [Elixir.Cordial.MachineLawsTest.«integer_credit_adds_to_existing_credit:requires/2»,
      Erlang.erlang.«is_integer/1», Lynx.Except.andAlso] at requires
  rename_i ki
  cases ki with
  | negSucc _ => simp at requires
  | ofNat km =>
    cases km with
    | zero => simp at requires
    | succ k' =>
      cases n <;> simp at requires
      rename_i ni
      cases ni with
      | negSucc _ => simp at requires
      | ofNat nm =>
        cases nm with
        | zero => simp at requires
        | succ n' =>
          have hk_ge : Erlang.erlang.«>=/2» (.integer (↑k' + 1)) (.integer 0) = .ok Lynx.Term.true := by
            simp [show (0 : Int) ≤ ↑k' + 1 by omega]
          have hk_gt : Erlang.erlang.«>/2» (.integer (↑k' + 1)) (.integer 0) = .ok Lynx.Term.true := by
            simp [show (0 : Int) < ↑k' + 1 by omega]
          have hn_gt : Erlang.erlang.«>/2» (.integer (↑n' + 1)) (.integer 0) = .ok Lynx.Term.true := by
            simp [show (0 : Int) < ↑n' + 1 by omega]
          have hne0_k : (↑k' + 1 : Int) ≠ 0 := by omega
          have hne0_n : (↑n' + 1 : Int) ≠ 0 := by omega
          have hnew :
              Elixir.Cordial.Machine.Syslog.«new/1» (.integer (↑k' + 1)) =
              .ok (Lynx.Term.map
                [(.atom "__struct__", .atom "Elixir.Cordial.Machine.Syslog"),
                 (.atom "phase", .atom "open"),
                 (.atom "active", .integer (↑k' + 1)),
                 (.atom "socket_armed?", .atom "false"),
                 (.atom "buffer",
                   Lynx.Term.map
                     [(.atom "__struct__", .atom "Elixir.Cordial.Wire.Buffer"),
                      (.atom "format", .atom "null"),
                      (.atom "data", .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
                      (.atom "max_frame_size", .integer 1048576)]),
                 (.atom "queue", .nil)]) := by
            simp [Elixir.Cordial.Machine.Syslog.«new/1»,
              Elixir.Cordial.Machine.Syslog.«new/2»,
              Elixir.Cordial.Machine.Syslog.«normalize_initial_active/1»,
              Elixir.Cordial.Wire.Buffer.«new/2»,
              Erlang.erlang.«is_integer/1»,
              Lynx.Term.isMember, Lynx.Except.orElse, Lynx.Except.andAlso,
              Lynx.Term.true, hk_ge, hne0_k]
          have hinit :
              Elixir.Cordial.Machine.Syslog.«init/1»
                (Lynx.Term.map
                  [(.atom "__struct__", .atom "Elixir.Cordial.Machine.Syslog"),
                   (.atom "phase", .atom "open"),
                   (.atom "active", .integer (↑k' + 1)),
                   (.atom "socket_armed?", .atom "false"),
                   (.atom "buffer",
                     Lynx.Term.map
                       [(.atom "__struct__", .atom "Elixir.Cordial.Wire.Buffer"),
                        (.atom "format", .atom "null"),
                        (.atom "data", .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
                        (.atom "max_frame_size", .integer 1048576)]),
                   (.atom "queue", .nil)]) =
              .ok (.tuple #[Lynx.Term.map
                [(.atom "__struct__", .atom "Elixir.Cordial.Machine.Syslog"),
                 (.atom "phase", .atom "open"),
                 (.atom "active", .integer (↑k' + 1)),
                 (.atom "socket_armed?", .atom "true"),
                 (.atom "buffer",
                   Lynx.Term.map
                     [(.atom "__struct__", .atom "Elixir.Cordial.Wire.Buffer"),
                      (.atom "format", .atom "null"),
                      (.atom "data", .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
                      (.atom "max_frame_size", .integer 1048576)]),
                 (.atom "queue", .nil)],
                .cons (.atom "pull_socket") .nil]) := by
            simp [Elixir.Cordial.Machine.Syslog.«init/1»,
              Elixir.Cordial.Machine.Syslog.«flush/2»,
              Elixir.Cordial.Machine.Syslog.«drain_entries/3»,
              Elixir.Cordial.Machine.Syslog.«has_credit?/1»,
              Erlang.erlang.«is_integer/1»,
              Erlang.erlang.«==/2», Erlang.erlang.«not/1», Erlang.erlang.«is_map/1»,
              Erlang.maps.«update/3», Erlang.lists.«reverse/1»,
              Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.isMember,
              Lynx.Except.andAlso, Lynx.Term.true, hk_gt]
          have hset :
              Elixir.Cordial.Machine.Syslog.«set_active/2»
                (Lynx.Term.map
                  [(.atom "__struct__", .atom "Elixir.Cordial.Machine.Syslog"),
                   (.atom "phase", .atom "open"),
                   (.atom "active", .integer (↑k' + 1)),
                   (.atom "socket_armed?", .atom "true"),
                   (.atom "buffer",
                     Lynx.Term.map
                       [(.atom "__struct__", .atom "Elixir.Cordial.Wire.Buffer"),
                        (.atom "format", .atom "null"),
                        (.atom "data", .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
                        (.atom "max_frame_size", .integer 1048576)]),
                   (.atom "queue", .nil)])
                (.integer (↑n' + 1)) =
              .ok (.tuple #[.atom "ok",
                Lynx.Term.map
                  [(.atom "__struct__", .atom "Elixir.Cordial.Machine.Syslog"),
                   (.atom "phase", .atom "open"),
                   (.atom "active", .integer ((↑k' + 1) + (↑n' + 1))),
                   (.atom "socket_armed?", .atom "true"),
                   (.atom "buffer",
                     Lynx.Term.map
                       [(.atom "__struct__", .atom "Elixir.Cordial.Wire.Buffer"),
                        (.atom "format", .atom "null"),
                        (.atom "data", .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
                        (.atom "max_frame_size", .integer 1048576)]),
                   (.atom "queue", .nil)],
                .nil]) := by
            simp [Elixir.Cordial.Machine.Syslog.«set_active/2»,
              Elixir.Cordial.Machine.Syslog.«merge_active/2»,
              Elixir.Cordial.Machine.Syslog.«flush/2»,
              Elixir.Cordial.Machine.Syslog.«drain_entries/3»,
              Erlang.erlang.«is_integer/1»,
              Erlang.erlang.«==/2», Erlang.erlang.«not/1», Erlang.erlang.«is_map/1»,
              Erlang.maps.«update/3», Erlang.lists.«reverse/1»,
              Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.isMember,
              Lynx.Except.andAlso, Lynx.Except.orElse,
              Lynx.Term.true, hk_gt, hn_gt, hne0_n]
          simp [Elixir.Cordial.MachineLawsTest.«integer_credit_adds_to_existing_credit:ensures/2»,
            hnew, hinit, hset, Lynx.Term.getMapKeys, Lynx.Except.andAlso, Lynx.Term.true]

theorem integer_credit_replaces_once_mode (n : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«integer_credit_replaces_once_mode:requires/1»
        n = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«integer_credit_replaces_once_mode:ensures/1»
      n = .ok Lynx.Term.true := by
  cases n <;>
    simp [Elixir.Cordial.MachineLawsTest.«integer_credit_replaces_once_mode:requires/1»,
      Erlang.erlang.«is_integer/1», Lynx.Except.andAlso] at requires
  rename_i ni
  cases ni with
  | negSucc _ => simp at requires
  | ofNat nm =>
    cases nm with
    | zero => simp at requires
    | succ n' =>
      have hn_gt : Erlang.erlang.«>/2» (.integer (↑n' + 1)) (.integer 0) = .ok Lynx.Term.true := by
        simp [show (0 : Int) < ↑n' + 1 by omega]
      have hne0_n : (↑n' + 1 : Int) ≠ 0 := by omega
      have hnew :
          Elixir.Cordial.Machine.Syslog.«new/1» (.atom "once") =
          .ok (Lynx.Term.map
            [(.atom "__struct__", .atom "Elixir.Cordial.Machine.Syslog"),
             (.atom "phase", .atom "open"),
             (.atom "active", .atom "once"),
             (.atom "socket_armed?", .atom "false"),
             (.atom "buffer",
               Lynx.Term.map
                 [(.atom "__struct__", .atom "Elixir.Cordial.Wire.Buffer"),
                  (.atom "format", .atom "null"),
                  (.atom "data", .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
                  (.atom "max_frame_size", .integer 1048576)]),
             (.atom "queue", .nil)]) := rfl
      have hinit :
          Elixir.Cordial.Machine.Syslog.«init/1»
            (Lynx.Term.map
              [(.atom "__struct__", .atom "Elixir.Cordial.Machine.Syslog"),
               (.atom "phase", .atom "open"),
               (.atom "active", .atom "once"),
               (.atom "socket_armed?", .atom "false"),
               (.atom "buffer",
                 Lynx.Term.map
                   [(.atom "__struct__", .atom "Elixir.Cordial.Wire.Buffer"),
                    (.atom "format", .atom "null"),
                    (.atom "data", .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
                    (.atom "max_frame_size", .integer 1048576)]),
               (.atom "queue", .nil)]) =
          .ok (.tuple #[Lynx.Term.map
            [(.atom "__struct__", .atom "Elixir.Cordial.Machine.Syslog"),
             (.atom "phase", .atom "open"),
             (.atom "active", .atom "once"),
             (.atom "socket_armed?", .atom "true"),
             (.atom "buffer",
               Lynx.Term.map
                 [(.atom "__struct__", .atom "Elixir.Cordial.Wire.Buffer"),
                  (.atom "format", .atom "null"),
                  (.atom "data", .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
                  (.atom "max_frame_size", .integer 1048576)]),
             (.atom "queue", .nil)],
            .cons (.atom "pull_socket") .nil]) := rfl
      have hset :
          Elixir.Cordial.Machine.Syslog.«set_active/2»
            (Lynx.Term.map
              [(.atom "__struct__", .atom "Elixir.Cordial.Machine.Syslog"),
               (.atom "phase", .atom "open"),
               (.atom "active", .atom "once"),
               (.atom "socket_armed?", .atom "true"),
               (.atom "buffer",
                 Lynx.Term.map
                   [(.atom "__struct__", .atom "Elixir.Cordial.Wire.Buffer"),
                    (.atom "format", .atom "null"),
                    (.atom "data", .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
                    (.atom "max_frame_size", .integer 1048576)]),
               (.atom "queue", .nil)])
            (.integer (↑n' + 1)) =
          .ok (.tuple #[.atom "ok",
            Lynx.Term.map
              [(.atom "__struct__", .atom "Elixir.Cordial.Machine.Syslog"),
               (.atom "phase", .atom "open"),
               (.atom "active", .integer (↑n' + 1)),
               (.atom "socket_armed?", .atom "true"),
               (.atom "buffer",
                 Lynx.Term.map
                   [(.atom "__struct__", .atom "Elixir.Cordial.Wire.Buffer"),
                    (.atom "format", .atom "null"),
                    (.atom "data", .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
                    (.atom "max_frame_size", .integer 1048576)]),
               (.atom "queue", .nil)],
            .nil]) := by
        simp [Elixir.Cordial.Machine.Syslog.«set_active/2»,
          Elixir.Cordial.Machine.Syslog.«merge_active/2»,
          Elixir.Cordial.Machine.Syslog.«flush/2»,
          Elixir.Cordial.Machine.Syslog.«drain_entries/3»,
          Erlang.erlang.«is_integer/1»,
          Erlang.erlang.«==/2», Erlang.erlang.«not/1», Erlang.erlang.«is_map/1»,
          Erlang.maps.«update/3», Erlang.lists.«reverse/1»,
          Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.isMember,
          Lynx.Except.andAlso, Lynx.Except.orElse,
          Lynx.Term.true, hn_gt, hne0_n]
      simp [Elixir.Cordial.MachineLawsTest.«integer_credit_replaces_once_mode:ensures/1»,
        hnew, hinit, hset, Lynx.Term.getMapKeys, Lynx.Except.andAlso, Lynx.Term.true]

end SyslogProofs
