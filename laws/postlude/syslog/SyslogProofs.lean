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

private def bin (bs : List UInt8) : Lynx.Term :=
  .bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)

private theorem matchTail_aligned (bs : List UInt8) :
    Lynx.Term.Bitstring.matchTail (bin bs) (.atom "all") 8 = Bool.true := by
  simp only [bin, Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.bitSize]
  by_cases h : (ByteArray.mk bs.toArray).size = 0 <;> simp [h]

private theorem take_one_single_byte (b : UInt8) (rest : List UInt8) (hb : b.toNat ≠ 0) :
    Elixir.Cordial.Wire.Buffer.«take_one/3» (.atom "null")
      (bin (b :: (0 : UInt8) :: rest)) (.integer 1) =
    .ok (.tuple #[.atom "ok", bin [b], bin rest]) := by
  have hmi1 := Lynx.Term.Bitstring.matchInteger_byte b ((0 : UInt8) :: rest)
    (Lynx.Term.Bitstring.valid_aligned _)
  have hmt1 := matchTail_aligned ((0 : UInt8) :: rest)
  have hmi0 := Lynx.Term.Bitstring.matchInteger_byte (0 : UInt8) rest
    (Lynx.Term.Bitstring.valid_aligned _)
  have hmt0 := matchTail_aligned rest
  dsimp only [bin] at hmt1 hmt0
  have hfind0 :
      Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin ((0 : UInt8) :: rest))
        (.integer 1) (.integer 1) =
      .ok (.tuple #[.atom "found", .integer 1]) := by
    unfold Elixir.Cordial.Wire.NullFrame.«find_null/3»
    simp only [bin, hmi0, hmt0, Lynx.Term.Bitstring.extract]
    rfl
  have hfind :
      Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin (b :: (0 : UInt8) :: rest))
        (.integer 0) (.integer 1) =
      .ok (.tuple #[.atom "found", .integer 1]) := by
    unfold Elixir.Cordial.Wire.NullFrame.«find_null/3»
    simp only [bin, hmi1, hmt1, Lynx.Term.Bitstring.extract]
    cases hbn : b.toNat with
    | zero => exact absurd hbn hb
    | succ k =>
      have hlt : Erlang.erlang.«</2» (.integer 0) (.integer 1) = .ok Lynx.Term.true := rfl
      have hadd : Erlang.erlang.«+/2» (.integer 0) (.integer 1) = .ok (.integer 1) := rfl
      change Lynx.Except.guard (Erlang.erlang.«</2» (.integer 0) (.integer 1))
        (fun _ => do
          let _3 ← Erlang.erlang.«+/2» (.integer 0) (.integer 1)
          Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin ((0 : UInt8) :: rest)) _3 (.integer 1))
        (fun _ => pure (.atom "too_large")) = .ok (.tuple #[.atom "found", .integer 1])
      simp only [hlt, hadd, Lynx.Except.guard, Lynx.Except.tryWith, Lynx.Term.true,
        bind, Except.bind, hfind0]
  have hsz : (ByteArray.mk (b :: (0 : UInt8) :: rest).toArray).size = rest.length + 2 := by
    simp [ByteArray.size]
  have hmb :
      Lynx.Term.Bitstring.matchBinary (bin (b :: (0 : UInt8) :: rest)) (.integer 1) 8 =
      some (bin [b], bin ((0 : UInt8) :: rest)) := by
    have hbits : 1 * 8 ≤ Lynx.Term.Bitstring.bitSize ⟨(b :: (0 : UInt8) :: rest).toArray⟩ 0 := by
      simp only [Lynx.Term.Bitstring.bitSize, hsz]
      simp; omega
    simp [bin, Lynx.Term.Bitstring.matchBinary, hbits]
  simp only [Elixir.Cordial.Wire.Buffer.«take_one/3»,
    Elixir.Cordial.Wire.NullFrame.«take_raw/2», hfind, hmb, Lynx.Term.Bitstring.extract,
    bind, Except.bind, pure, Except.pure]
  dsimp only [bin]
  simp only [hmi0, hmt0]
  rfl

private theorem byte_ne_zero_of_neq {b : UInt8}
    (h : Erlang.erlang.«=/=/2» (bin [b]) (bin [0]) = .ok Lynx.Term.true) :
    b.toNat ≠ 0 := by
  intro h0
  have hb0 : b = (0 : UInt8) := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; exact h0
  subst hb0
  have hf : Erlang.erlang.«=/=/2» (bin [0]) (bin [0]) = .ok (.atom "false") := rfl
  rw [hf] at h
  simp [Lynx.Term.true] at h

private theorem byte_size_list (bs : List UInt8) (t : Fin 8) (v : Lynx.Term.Bitstring.Valid ⟨⟨bs⟩⟩ t) :
    Erlang.erlang.«byte_size/1» (.bitstring ⟨⟨bs⟩⟩ t v) = .ok (.integer bs.length) := by
  simp [Erlang.erlang.«byte_size/1», ByteArray.size]

theorem deferred_framing_error_preserves_prefix_and_drains_fifo (e1 e2 : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«deferred_framing_error_preserves_prefix_and_drains_fifo:requires/2»
        e1 e2 = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«deferred_framing_error_preserves_prefix_and_drains_fifo:ensures/2»
      e1 e2 = .ok Lynx.Term.true := by
  cases e1 <;>
    simp [Elixir.Cordial.MachineLawsTest.«deferred_framing_error_preserves_prefix_and_drains_fifo:requires/2»,
      Erlang.erlang.«is_binary/1», Lynx.Except.andAlso] at requires
  rename_i ba1 t1 v1
  rcases t1 with ⟨n1, hn1⟩
  cases n1 with
  | succ _ => simp at requires
  | zero =>
    rcases ba1 with ⟨⟨l1⟩⟩
    cases l1 with
    | nil =>
      rw [byte_size_list []] at requires
      simp at requires
    | cons b1 r1 =>
      cases r1 with
      | cons b1' r1' =>
        rw [byte_size_list (b1 :: b1' :: r1')] at requires
        have hne : Erlang.erlang.«=:=/2» (.integer ↑(b1 :: b1' :: r1').length) (.integer 1) =
            .ok (.atom "false") := by
          simp [Erlang.erlang.«=:=/2», Lynx.Term.compareExact, Lynx.Term.fuel,
            Lynx.Term.Compare.compareStep]
          omega
        simp only [bind, Except.bind] at requires
        rw [hne] at requires
        simp at requires
      | nil =>
        rw [byte_size_list [b1]] at requires
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Int.natCast_one] at requires
        have h1eq : Erlang.erlang.«=:=/2» (.integer 1) (.integer 1) = .ok (.atom "true") := rfl
        simp only [h1eq, bind, Except.bind] at requires
        cases hneq1 : Erlang.erlang.«=/=/2» (bin [b1]) (bin [0]) with
        | error _ => simp only [bin] at hneq1; simp [hneq1] at requires
        | ok vneq1 =>
          cases vneq1 with
          | atom s1 =>
            by_cases hs1 : s1 = "true"
            · subst hs1
              have hb1_ne : b1.toNat ≠ 0 := byte_ne_zero_of_neq hneq1
              simp only [bin] at hneq1
              simp [hneq1] at requires
              cases e2 <;> try simp at requires
              rename_i ba2 t2 v2
              rcases t2 with ⟨n2, hn2⟩
              cases n2 with
              | succ _ => simp at requires
              | zero =>
                rcases ba2 with ⟨⟨l2⟩⟩
                cases l2 with
                | nil =>
                  rw [byte_size_list []] at requires
                  simp at requires
                | cons b2 r2 =>
                  cases r2 with
                  | cons b2' r2' =>
                    rw [byte_size_list (b2 :: b2' :: r2')] at requires
                    have hne : Erlang.erlang.«=:=/2» (.integer ↑(b2 :: b2' :: r2').length) (.integer 1) =
                        .ok (.atom "false") := by
                      simp [Erlang.erlang.«=:=/2», Lynx.Term.compareExact, Lynx.Term.fuel,
                        Lynx.Term.Compare.compareStep]
                      omega
                    dsimp only at requires
                    rw [hne] at requires
                    simp at requires
                  | nil =>
                    rw [byte_size_list [b2]] at requires
                    simp only [List.length_cons, List.length_nil, Nat.zero_add, Int.natCast_one,
                      h1eq] at requires
                    have hreq2 : Erlang.erlang.«=/=/2» (bin [b2]) (bin [0]) = .ok Lynx.Term.true := by
                      simpa [bin] using requires
                    have hb2_ne : b2.toNat ≠ 0 := byte_ne_zero_of_neq hreq2
                    have htake1 := take_one_single_byte b1 [b2, 0, 1, 2, 0] hb1_ne
                    have htake2 := take_one_single_byte b2 [1, 2, 0] hb2_ne
                    have hfind_err :
                        Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin [1, 2, 0]) (.integer 0) (.integer 1) =
                        .ok (.atom "too_large") := by
                      have hmi1 := Lynx.Term.Bitstring.matchInteger_byte 1 [2, 0] (Lynx.Term.Bitstring.valid_aligned _)
                      have hmt1 := matchTail_aligned [2, 0]
                      have hmi2 := Lynx.Term.Bitstring.matchInteger_byte 2 [0] (Lynx.Term.Bitstring.valid_aligned _)
                      have hmt2 := matchTail_aligned [0]
                      dsimp only [bin] at hmt1 hmt2
                      have hstep2 :
                          Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin [2, 0]) (.integer 1) (.integer 1) =
                          .ok (.atom "too_large") := by
                        have hge : Erlang.erlang.«</2» (.integer 1) (.integer 1) = .ok Lynx.Term.false := rfl
                        unfold Elixir.Cordial.Wire.NullFrame.«find_null/3»
                        simp [bin, hmi2, hmt2, hge, Lynx.Term.Bitstring.extract, Lynx.Term.false]
                      have hlt01 : Erlang.erlang.«</2» (.integer 0) (.integer 1) = .ok Lynx.Term.true := rfl
                      have hadd01 : Erlang.erlang.«+/2» (.integer 0) (.integer 1) = .ok (.integer 1) := rfl
                      unfold Elixir.Cordial.Wire.NullFrame.«find_null/3»
                      simp only [bin, hmi1, hmt1, Lynx.Term.Bitstring.extract]
                      change Lynx.Except.guard (Erlang.erlang.«</2» (.integer 0) (.integer 1))
                        (fun _ => do
                          let _3 ← Erlang.erlang.«+/2» (.integer 0) (.integer 1)
                          Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin [2, 0]) _3 (.integer 1))
                        (fun _ => pure (.atom "too_large")) = .ok (.atom "too_large")
                      simp only [hlt01, hadd01, Lynx.Except.guard, Lynx.Except.tryWith, Lynx.Term.true,
                        bind, Except.bind, hstep2]
                    have htake3 :
                        Elixir.Cordial.Wire.Buffer.«take_one/3» (.atom "null") (bin [1, 2, 0]) (.integer 1) =
                        .ok (.tuple #[.atom "error",
                          Lynx.Term.map
                            [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
                             (.atom "__exception__", .atom "true"),
                             (.atom "reason", .atom "invalid_frame"),
                             (.atom "detail", .atom "frame_too_large")]]) := by
                      dsimp only [bin] at hfind_err
                      simp [bin, Elixir.Cordial.Wire.Buffer.«take_one/3»,
                        Elixir.Cordial.Wire.NullFrame.«take_raw/2»,
                        Elixir.Cordial.Error.«new/2», hfind_err]
                    have hdrain :
                        Elixir.Cordial.Wire.Buffer.«drain/4» (.atom "null")
                          (bin [b1, 0, b2, 0, 1, 2, 0]) (.integer 1) .nil =
                        .ok (.tuple #[.atom "error", .cons (bin [b2]) (.cons (bin [b1]) .nil),
                          Lynx.Term.map
                            [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
                             (.atom "__exception__", .atom "true"),
                             (.atom "reason", .atom "invalid_frame"),
                             (.atom "detail", .atom "frame_too_large")]]) := by
                      rw [Elixir.Cordial.Wire.Buffer.«drain/4»]
                      simp only [htake1, bind, Except.bind]
                      rw [Elixir.Cordial.Wire.Buffer.«drain/4»]
                      simp only [htake2, bind, Except.bind]
                      rw [Elixir.Cordial.Wire.Buffer.«drain/4»]
                      simp only [htake3, bind, Except.bind, pure, Except.pure]
                    have hfeed :
                        Elixir.Cordial.Wire.Buffer.«feed/2»
                          (Lynx.Term.map
                            [(.atom "__struct__", .atom "Elixir.Cordial.Wire.Buffer"),
                             (.atom "format", .atom "null"),
                             (.atom "data", bin []),
                             (.atom "max_frame_size", .integer 1)])
                          (bin [b1, 0, b2, 0, 1, 2, 0]) =
                        .ok (.tuple #[.atom "error", .cons (bin [b1]) (.cons (bin [b2]) .nil),
                          Lynx.Term.map
                            [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
                             (.atom "__exception__", .atom "true"),
                             (.atom "reason", .atom "invalid_frame"),
                             (.atom "detail", .atom "frame_too_large")]]) := by
                      have hcat :
                          (Except.bind (Lynx.Term.Bitstring.binarySegment (bin []) (.atom "all") 8)
                            (fun s => Except.bind (Lynx.Term.Bitstring.binarySegment (bin [b1, 0, b2, 0, 1, 2, 0]) (.atom "all") 8)
                              (fun t => Lynx.Term.Bitstring.append s t))) =
                          .ok (bin [b1, 0, b2, 0, 1, 2, 0]) := by
                        simp only [bin, Lynx.Term.Bitstring.binarySegment_aligned, Except.bind,
                          Lynx.Term.Bitstring.append_bytes, List.nil_append]
                      unfold Elixir.Cordial.Wire.Buffer.«feed/2»
                      change (do
                        let comb ← Except.bind (Lynx.Term.Bitstring.binarySegment (bin []) (.atom "all") 8)
                          (fun s => Except.bind (Lynx.Term.Bitstring.binarySegment (bin [b1, 0, b2, 0, 1, 2, 0]) (.atom "all") 8)
                            (fun t => Lynx.Term.Bitstring.append s t))
                        let res ← Elixir.Cordial.Wire.Buffer.«drain/4» (.atom "null") comb (.integer 1) .nil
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
                                     (.atom "data", bin []),
                                     (.atom "max_frame_size", .integer 1)]))
                                  (fun _ => Erlang.maps.«update/3» (.atom "data") rest
                                    (Lynx.Term.map
                                      [(.atom "__struct__", .atom "Elixir.Cordial.Wire.Buffer"),
                                       (.atom "format", .atom "null"),
                                       (.atom "data", bin []),
                                       (.atom "max_frame_size", .integer 1)]))
                                  lynxMatchNext)
                              (fun _ => .error (.error (.tuple #[.atom "badmap",
                                Lynx.Term.map
                                  [(.atom "__struct__", .atom "Elixir.Cordial.Wire.Buffer"),
                                   (.atom "format", .atom "null"),
                                   (.atom "data", bin []),
                                   (.atom "max_frame_size", .integer 1)]])))
                          pure (Lynx.Term.tuple #[.atom "ok", frames, nextBuf])
                        | .tuple ⟨[.atom "error", rev, err]⟩ => do
                          let frames ← Erlang.lists.«reverse/1» rev
                          pure (Lynx.Term.tuple #[.atom "error", frames, err])
                        | other => .error (.error (.tuple #[.atom "case_clause", other]))) = _
                      rw [hcat]
                      simp only [bind, Except.bind, hdrain, Erlang.lists.«reverse/1», pure, Except.pure]
                    have hchunk :
                        (Except.bind (Lynx.Term.Bitstring.binarySegment (bin [b1]) (.atom "all") 8)
                          (fun s1 => Except.bind
                            (Except.bind (Lynx.Term.Bitstring.integerSegment (.integer 0) (.integer 8) 1 Bool.false)
                              (fun s2 => Except.bind
                                (Except.bind (Lynx.Term.Bitstring.binarySegment (bin [b2]) (.atom "all") 8)
                                  (fun s3 => Except.bind
                                    (Except.bind (Lynx.Term.Bitstring.integerSegment (.integer 0) (.integer 8) 1 Bool.false)
                                      (fun s4 => Except.bind
                                        (Except.bind (Lynx.Term.Bitstring.integerSegment (.integer 1) (.integer 8) 1 Bool.false)
                                          (fun s5 => Except.bind
                                            (Except.bind (Lynx.Term.Bitstring.integerSegment (.integer 2) (.integer 8) 1 Bool.false)
                                              (fun s6 => Except.bind
                                                (Lynx.Term.Bitstring.integerSegment (.integer 0) (.integer 8) 1 Bool.false)
                                                (fun s7 => Lynx.Term.Bitstring.append s6 s7)))
                                            (fun t => Lynx.Term.Bitstring.append s5 t)))
                                        (fun t => Lynx.Term.Bitstring.append s4 t)))
                                    (fun t => Lynx.Term.Bitstring.append s3 t)))
                                (fun t => Lynx.Term.Bitstring.append s2 t)))
                            (fun t => Lynx.Term.Bitstring.append s1 t))) =
                        .ok (bin [b1, 0, b2, 0, 1, 2, 0]) := by
                      have h0 : Lynx.Term.Bitstring.integerSegment (.integer 0) (.integer 8) 1 Bool.false = .ok (bin [0]) := rfl
                      have h1 : Lynx.Term.Bitstring.integerSegment (.integer 1) (.integer 8) 1 Bool.false = .ok (bin [1]) := rfl
                      have h2 : Lynx.Term.Bitstring.integerSegment (.integer 2) (.integer 8) 1 Bool.false = .ok (bin [2]) := rfl
                      simp only [bin, h0, h1, h2, Lynx.Term.Bitstring.binarySegment_aligned,
                        Lynx.Term.Bitstring.append_bytes, Except.bind, List.cons_append, List.nil_append]
                    have hnew0 :
                        Elixir.Cordial.Machine.Syslog.«new/2» (.atom "once") (.integer 1) =
                        .ok (Lynx.Term.map
                          [(.atom "__struct__", .atom "Elixir.Cordial.Machine.Syslog"),
                           (.atom "phase", .atom "open"),
                           (.atom "active", .atom "once"),
                           (.atom "socket_armed?", .atom "false"),
                           (.atom "buffer",
                             Lynx.Term.map
                               [(.atom "__struct__", .atom "Elixir.Cordial.Wire.Buffer"),
                                (.atom "format", .atom "null"),
                                (.atom "data", bin []),
                                (.atom "max_frame_size", .integer 1)]),
                           (.atom "queue", .nil)]) := rfl
                    have hinit0 :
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
                                  (.atom "data", bin []),
                                  (.atom "max_frame_size", .integer 1)]),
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
                                (.atom "data", bin []),
                                (.atom "max_frame_size", .integer 1)]),
                           (.atom "queue", .nil)],
                          .cons (.atom "pull_socket") .nil]) := rfl
                    dsimp only [bin] at hnew0 hinit0 hfeed hchunk
                    simp [Elixir.Cordial.MachineLawsTest.«deferred_framing_error_preserves_prefix_and_drains_fifo:ensures/2»,
                      Elixir.Cordial.Error.«new/2»,
                      hnew0, hinit0, hchunk,
                      Elixir.Cordial.Machine.Syslog.«step/2»,
                      Elixir.Cordial.Machine.Syslog.«set_active/2»,
                      Elixir.Cordial.Machine.Syslog.«merge_active/2»,
                      Elixir.Cordial.Machine.Syslog.«flush_draining/3»,
                      Elixir.Cordial.Machine.Syslog.«drain_entries/3»,
                      Elixir.Cordial.Machine.Syslog.«append_list/2»,
                      hfeed,
                      Erlang.maps.«update/3»,
                      Erlang.lists.«reverse/1»,
                      Lynx.Term.getMapKeys, Lynx.Term.mapPut]
            · simp only [bin] at hneq1
              by_cases hf1 : s1 = "false"
              · subst hf1; simp [hneq1] at requires
              · simp [hneq1] at requires
                split at requires <;> simp_all
          | _ => simp only [bin] at hneq1; simp [hneq1] at requires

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
