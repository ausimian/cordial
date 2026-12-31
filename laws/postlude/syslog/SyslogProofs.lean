module

public import Lynx
public import Erlang.lists
public import Elixir.Cordial.Wire.NullFrame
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

theorem deferred_framing_error_preserves_prefix_and_drains_fifo (e1 e2 : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«deferred_framing_error_preserves_prefix_and_drains_fifo:requires/2»
        e1 e2 = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«deferred_framing_error_preserves_prefix_and_drains_fifo:ensures/2»
      e1 e2 = .ok Lynx.Term.true := by
  cases e1 <;>
    simp [Elixir.Cordial.MachineLawsTest.«deferred_framing_error_preserves_prefix_and_drains_fifo:requires/2»,
      Erlang.erlang.«is_binary/1», Lynx.Except.andAlso] at requires
  rename_i b1 t1 v1
  rcases t1 with ⟨n1, hn1⟩
  cases n1 with
  | zero =>
    cases e2 <;> simp at requires
    rename_i b2 t2 v2
    rcases t2 with ⟨n2, hn2⟩
    cases n2 with
    | zero =>
      have hfind :
          Elixir.Cordial.Wire.NullFrame.«find_null/3»
            (.bitstring ⟨#[1, 0]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
            (.integer 0) (.integer 0) =
          .ok (.atom "too_large") := by
        have hmi :
            Lynx.Term.Bitstring.matchInteger
              (.bitstring ⟨([1, 0] : List UInt8).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
              (.integer 8) 1 Bool.false Bool.false =
            some (.integer (1 : UInt8).toNat,
              .bitstring ⟨([0] : List UInt8).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) :=
          Lynx.Term.Bitstring.matchInteger_byte 1 [0] (Lynx.Term.Bitstring.valid_aligned _)
        have hmt :
            Lynx.Term.Bitstring.matchTail
              (.bitstring ⟨([0] : List UInt8).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
              (.atom "all") 8 = Bool.true := by
          simp only [Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.bitSize]
          by_cases h : (ByteArray.mk #[0]).size = 0 <;> simp [h]
        unfold Elixir.Cordial.Wire.NullFrame.«find_null/3»
        simp [hmi, hmt, Lynx.Term.Bitstring.extract, Lynx.Term.false]
      have htake :
          Elixir.Cordial.Wire.Buffer.«take_one/3» (.atom "null")
            (.bitstring ⟨#[1, 0]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
            (.integer 0) =
          .ok (.tuple #[.atom "error",
            Lynx.Term.map
              [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
               (.atom "__exception__", .atom "true"),
               (.atom "reason", .atom "invalid_frame"),
               (.atom "detail", .atom "frame_too_large")]]) := by
        simp [Elixir.Cordial.Wire.Buffer.«take_one/3»,
          Elixir.Cordial.Wire.NullFrame.«take_raw/2»,
          Elixir.Cordial.Error.«new/2», hfind]
      have hdrain :
          Elixir.Cordial.Wire.Buffer.«drain/4» (.atom "null")
            (.bitstring ⟨#[1, 0]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
            (.integer 0) .nil =
          .ok (.tuple #[.atom "error", .nil,
            Lynx.Term.map
              [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
               (.atom "__exception__", .atom "true"),
               (.atom "reason", .atom "invalid_frame"),
               (.atom "detail", .atom "frame_too_large")]]) := by
        rw [Elixir.Cordial.Wire.Buffer.«drain/4»]
        simp only [htake, bind, Except.bind, pure, Except.pure]
      have hfeed :
          Elixir.Cordial.Wire.Buffer.«feed/2»
            (Lynx.Term.map
              [(.atom "__struct__", .atom "Elixir.Cordial.Wire.Buffer"),
               (.atom "format", .atom "null"),
               (.atom "data", .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
               (.atom "max_frame_size", .integer 0)])
            (.bitstring ⟨#[1, 0]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
          .ok (.tuple #[.atom "error", .nil,
            Lynx.Term.map
              [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
               (.atom "__exception__", .atom "true"),
               (.atom "reason", .atom "invalid_frame"),
               (.atom "detail", .atom "frame_too_large")]]) := by
        unfold Elixir.Cordial.Wire.Buffer.«feed/2»
        change (do
          let res ← Elixir.Cordial.Wire.Buffer.«drain/4» (.atom "null")
            (.bitstring ⟨#[1, 0]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) (.integer 0) .nil
          match res with
          | .tuple ⟨[.atom "ok", rev, rest]⟩ => do
            let frames ← Erlang.lists.«reverse/1» rev
            let nextBuf ←
              (fun {lynxValue : Type} (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
                  (lynxNext : Unit → Except Lynx.Exception lynxValue) => lynxBody lynxNext)
                (fun lynxMatchNext =>
                  Lynx.Except.guard (Erlang.erlang.«is_map/1»
                    (Lynx.Term.map
                      [(.atom "__struct__", .atom "Elixir.Cordial.Wire.Buffer"),
                       (.atom "format", .atom "null"),
                       (.atom "data", .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
                       (.atom "max_frame_size", .integer 0)]))
                    (fun _ => Erlang.maps.«update/3» (.atom "data") rest
                      (Lynx.Term.map
                        [(.atom "__struct__", .atom "Elixir.Cordial.Wire.Buffer"),
                         (.atom "format", .atom "null"),
                         (.atom "data", .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
                         (.atom "max_frame_size", .integer 0)]))
                    lynxMatchNext)
                (fun _ => .error (.error (.tuple #[.atom "badmap",
                  Lynx.Term.map
                    [(.atom "__struct__", .atom "Elixir.Cordial.Wire.Buffer"),
                     (.atom "format", .atom "null"),
                     (.atom "data", .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
                     (.atom "max_frame_size", .integer 0)]])))
            pure (Lynx.Term.tuple #[.atom "ok", frames, nextBuf])
          | .tuple ⟨[.atom "error", rev, err]⟩ => do
            let frames ← Erlang.lists.«reverse/1» rev
            pure (Lynx.Term.tuple #[.atom "error", frames, err])
          | other => .error (.error (.tuple #[.atom "case_clause", other]))) = _
        rw [hdrain]
        rfl
      simp [Elixir.Cordial.MachineLawsTest.«deferred_framing_error_preserves_prefix_and_drains_fifo:ensures/2»,
        Elixir.Cordial.Error.«new/2»,
        Elixir.Cordial.Machine.Syslog.«new/2»,
        Elixir.Cordial.Machine.Syslog.«normalize_initial_active/1»,
        Elixir.Cordial.Machine.Syslog.«step/2»,
        Elixir.Cordial.Machine.Syslog.«set_active/2»,
        Elixir.Cordial.Machine.Syslog.«merge_active/2»,
        Elixir.Cordial.Machine.Syslog.«flush_draining/3»,
        Elixir.Cordial.Machine.Syslog.«drain_entries/3»,
        Elixir.Cordial.Machine.Syslog.«append_list/2»,
        Elixir.Cordial.Wire.Buffer.«new/2»,
        hfeed,
        Erlang.maps.«update/3»,
        Erlang.lists.«reverse/1»,
        Lynx.Term.getMapKeys, Lynx.Term.mapPut]
    | succ _ => simp at requires
  | succ _ => simp at requires

theorem draining_set_active_never_pulls_socket_and_delivers_fifo (e1 e2 err : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«draining_set_active_never_pulls_socket_and_delivers_fifo:requires/3»
        e1 e2 err = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«draining_set_active_never_pulls_socket_and_delivers_fifo:ensures/3»
      e1 e2 err = .ok Lynx.Term.true := by
  cases e1 <;>
    simp [Elixir.Cordial.MachineLawsTest.«draining_set_active_never_pulls_socket_and_delivers_fifo:requires/3»,
      Erlang.erlang.«is_binary/1», Lynx.Except.andAlso] at requires
  rename_i b1 t1 v1
  rcases t1 with ⟨n1, hn1⟩
  cases n1 with
  | zero =>
    cases e2 <;> simp at requires
    rename_i b2 t2 v2
    rcases t2 with ⟨n2, hn2⟩
    cases n2 with
    | zero =>
      simp [Elixir.Cordial.MachineLawsTest.«draining_set_active_never_pulls_socket_and_delivers_fifo:ensures/3»,
        Elixir.Cordial.Machine.Syslog.«new/1»,
        Elixir.Cordial.Machine.Syslog.«new/2»,
        Elixir.Cordial.Machine.Syslog.«normalize_initial_active/1»,
        Elixir.Cordial.Machine.Syslog.«set_active/2»,
        Elixir.Cordial.Machine.Syslog.«merge_active/2»,
        Elixir.Cordial.Machine.Syslog.«flush_draining/3»,
        Elixir.Cordial.Machine.Syslog.«drain_entries/3»,
        Elixir.Cordial.Wire.Buffer.«new/2»,
        Erlang.maps.«update/3»,
        Erlang.lists.«reverse/1»,
        Lynx.Term.getMapKeys, Lynx.Term.mapPut]
    | succ _ => simp at requires
  | succ _ => simp at requires

end SyslogProofs
