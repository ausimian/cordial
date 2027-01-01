module

public import Lynx
public import Erlang.lists
public import Elixir.Cordial.Error
public import Elixir.Cordial.Wire.HTTP2
public import Elixir.Cordial.HTTP2XPCLawsTest

@[expose] public section

namespace HTTP2FeedProofs

open Lynx.Term.Bitstring

private def bin (bs : List UInt8) : Lynx.Term :=
  .bitstring ⟨bs.toArray⟩ 0 (valid_aligned _)

private abbrev errObj (detail : Lynx.Term) : Lynx.Term :=
  .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
    (.atom "__exception__", .atom "true"),
    (.atom "reason", .atom "invalid_frame"),
    (.atom "detail", detail)]

private def errTerm (detail : Lynx.Term) : Lynx.Term :=
  .tuple #[.atom "error", errObj detail]

@[simp] private theorem is_binary_bin (bs : List UInt8) :
    Erlang.erlang.«is_binary/1» (bin bs) = .ok Lynx.Term.true := rfl

@[simp] private theorem byte_size_bin (bs : List UInt8) :
    Erlang.erlang.«byte_size/1» (bin bs) = .ok (.integer bs.length) := by
  simp [bin, Erlang.erlang.«byte_size/1», ByteArray.size]

private theorem matchTail_aligned (bs : List UInt8) :
    matchTail (bin bs) (.atom "all") 8 = Bool.true := by
  simp only [bin, matchTail, bitSize]
  by_cases h : (ByteArray.mk bs.toArray).size = 0 <;> simp [h]

private theorem matchTail_size (bs : List UInt8) :
    matchTail (bin bs) (.integer bs.length) 8 = Bool.true := by
  have hsz : (ByteArray.mk bs.toArray).size = bs.length := by simp [ByteArray.size]
  simp only [bin, matchTail, bitSize, hsz]
  by_cases h0 : bs.length = 0 <;> simp [h0]

private theorem matchBinary_prefix (bs : List UInt8) (n : Nat) (hle : n ≤ bs.length) :
    matchBinary (bin bs) (.integer n) 8 =
      some (bin (bs.take n), bin (bs.drop n)) := by
  have hsz : (ByteArray.mk bs.toArray).size = bs.length := by simp [ByteArray.size]
  have hbits : n * 8 ≤ bitSize ⟨bs.toArray⟩ 0 := by
    simp only [bitSize, hsz]
    by_cases h0 : bs.length = 0
    · omega
    · simp [h0]; omega
  simp [bin, matchBinary, hbits, show n * 8 / 8 = n by omega]

private theorem matchEnd_empty : matchEnd (bin []) = Bool.true := by decide

private theorem reverse1_list (xs : List Lynx.Term) :
    Erlang.lists.«reverse/1» (Lynx.Term.list xs) = .ok (Lynx.Term.list xs.reverse) := by
  cases xs with
  | nil => rfl
  | cons a xs1 =>
    cases xs1 with
    | nil => rfl
    | cons b xs2 =>
      cases xs2 with
      | nil => rfl
      | cons c xs3 =>
        change Erlang.lists.«reverse/2» (Lynx.Term.list (c :: xs3)) (Lynx.Term.list [b, a]) = _
        rw [Erlang.lists.«reverse/2_lists»]
        simp [List.reverse_cons, List.append_assoc]

private theorem toBits_append_list (a b : List UInt8) :
    toBits ⟨(a ++ b).toArray⟩ 0 = toBits ⟨a.toArray⟩ 0 ++ toBits ⟨b.toArray⟩ 0 := by
  have h : append (bin a) (bin b) = .ok (bin (a ++ b)) := by
    simp [bin, append_bytes]
  have h2 : append (ofBits (toBits ⟨a.toArray⟩ 0)) (ofBits (toBits ⟨b.toArray⟩ 0)) =
      .ok (ofBits (toBits ⟨a.toArray⟩ 0 ++ toBits ⟨b.toArray⟩ 0)) :=
    append_bits _ _
  rw [ofBits_toBits_aligned, ofBits_toBits_aligned] at h2
  change append (bin a) (bin b) = _ at h2
  rw [h] at h2
  have heq : bin (a ++ b) = ofBits (toBits ⟨a.toArray⟩ 0 ++ toBits ⟨b.toArray⟩ 0) :=
    Except.ok.inj h2
  have htb := congrArg (fun t => match t with | .bitstring ba l _ => toBits ba l | _ => []) heq
  simpa only [bin, ofBits, pack_toBits] using htb

@[simp] private theorem neq_true_nil :
    Erlang.erlang.«/=/2» (.atom "true") (.atom "nil") = .ok (.atom "true") := rfl

@[simp] private theorem neq_true_false :
    Erlang.erlang.«/=/2» (.atom "true") (.atom "false") = .ok (.atom "true") := rfl

@[simp] private theorem neq_false_nil :
    Erlang.erlang.«/=/2» (.atom "false") (.atom "nil") = .ok (.atom "true") := rfl

@[simp] private theorem neq_false_false :
    Erlang.erlang.«/=/2» (.atom "false") (.atom "false") = .ok (.atom "false") := rfl

private theorem flag_set_cases (fl : Nat) (mask : Int) :
    Elixir.Cordial.Wire.HTTP2.«flag_set?/2» (.integer fl) (.integer mask) = .ok (.atom "true") ∨
    Elixir.Cordial.Wire.HTTP2.«flag_set?/2» (.integer fl) (.integer mask) = .ok (.atom "false") := by
  unfold Elixir.Cordial.Wire.HTTP2.«flag_set?/2»
  have hband : ∃ k : Int, Erlang.erlang.«band/2» (.integer fl) (.integer mask) = .ok (.integer k) := by
    cases mask with
    | ofNat m => exact ⟨Int.ofNat (fl &&& m), rfl⟩
    | negSucc m => exact ⟨Int.ofNat (fl ^^^ (fl &&& m)), rfl⟩
  rcases hband with ⟨k, hk⟩
  rw [hk]
  by_cases h0 : k = 0
  · right; simp [h0]
  · left; simp [h0]

private theorem strip_padding_cases (bs : List UInt8) :
    (∃ d : List UInt8,
      Elixir.Cordial.Wire.HTTP2.«strip_padding/1» (bin bs) = .ok (.tuple #[.atom "ok", bin d])) ∨
    Elixir.Cordial.Wire.HTTP2.«strip_padding/1» (bin bs) = .ok (errTerm (.atom "invalid_http2_padding")) := by
  cases bs with
  | nil =>
    right
    unfold Elixir.Cordial.Wire.HTTP2.«strip_padding/1»
    simp [bin, matchInteger_byte_nil, extract, Elixir.Cordial.Error.«new/2», errTerm]
  | cons b rest =>
    have hmi : matchInteger (bin (b :: rest)) (.integer 8) 1 Bool.false Bool.false =
        some (.integer b.toNat, bin rest) := matchInteger_byte b rest (valid_aligned _)
    have hmt := matchTail_aligned rest
    by_cases hle : b.toNat ≤ rest.length
    · left
      let dlen : Nat := rest.length - b.toNat
      have hsub : (rest.length : Int) - (b.toNat : Int) = (dlen : Int) := by omega
      have hmb := matchBinary_prefix rest dlen (by omega)
      have hmt_pad : matchTail (bin (rest.drop dlen)) (.integer b.toNat) 8 = Bool.true := by
        have hlen_drop : (rest.drop dlen).length = b.toNat := by simp [dlen]; omega
        rw [← hlen_drop]; exact matchTail_size _
      refine ⟨rest.take dlen, ?_⟩
      unfold Elixir.Cordial.Wire.HTTP2.«strip_padding/1»
      simp [hmi, hmt, extract, show (b.toNat : Int) ≤ (rest.length : Int) by omega,
        hsub, hmb, hmt_pad]
    · right
      unfold Elixir.Cordial.Wire.HTTP2.«strip_padding/1»
      simp [hmi, hmt, extract, show ¬ (b.toNat : Int) ≤ (rest.length : Int) by omega,
        Elixir.Cordial.Error.«new/2», errTerm]

private theorem strip_priority_true_cases (bs : List UInt8) :
    (∃ d : List UInt8,
      Elixir.Cordial.Wire.HTTP2.«strip_priority/2» (bin bs) (.atom "true") =
        .ok (.tuple #[.atom "ok", bin d])) ∨
    Elixir.Cordial.Wire.HTTP2.«strip_priority/2» (bin bs) (.atom "true") =
      .ok (errTerm (.atom "invalid_http2_padding")) := by
  by_cases h5 : 5 ≤ bs.length
  · left
    have hmb : matchBinary (bin bs) (.integer 5) 8 = some (bin (bs.take 5), bin (bs.drop 5)) :=
      matchBinary_prefix bs 5 h5
    have hmt := matchTail_aligned (bs.drop 5)
    refine ⟨bs.drop 5, ?_⟩
    unfold Elixir.Cordial.Wire.HTTP2.«strip_priority/2»
    simp [hmb, hmt, extract]
  · right
    have hmb_none : matchBinary (bin bs) (.integer 5) 8 = none := by
      have hsz : (ByteArray.mk bs.toArray).size = bs.length := by simp [ByteArray.size]
      have hnot : ¬ (5 * 8 ≤ bitSize ⟨bs.toArray⟩ 0) := by
        simp only [bitSize, hsz]
        by_cases h0 : bs.length = 0 <;> simp [h0] <;> omega
      simp [bin, matchBinary, hnot]
    unfold Elixir.Cordial.Wire.HTTP2.«strip_priority/2»
    simp [hmb_none, extract, Elixir.Cordial.Error.«new/2», errTerm]

private theorem validate_setting_value_cases (id val : Nat) :
    (do
      let name ← Elixir.Cordial.Wire.HTTP2.«setting_name/1» (.integer id)
      Elixir.Cordial.Wire.HTTP2.«validate_setting_value/2» name (.integer val)) = .ok (.atom "ok") ∨
    ∃ detail : Lynx.Term,
      (do
        let name ← Elixir.Cordial.Wire.HTTP2.«setting_name/1» (.integer id)
        Elixir.Cordial.Wire.HTTP2.«validate_setting_value/2» name (.integer val)) = .ok (errTerm detail) := by
  match id with
  | 1 => left; rfl
  | 2 =>
    by_cases h01 : val = 0 ∨ val = 1
    · left; rcases h01 with rfl | rfl <;> rfl
    · right
      have hne0 : val ≠ 0 := by omega
      have hne1 : (val : Int) ≠ 1 := by omega
      refine ⟨.tuple #[.atom "invalid_setting_value", .atom "enable_push", .integer val], ?_⟩
      simp [Elixir.Cordial.Wire.HTTP2.«setting_name/1»,
        Elixir.Cordial.Wire.HTTP2.«validate_setting_value/2»,
        Elixir.Cordial.Error.«new/2», errTerm, hne0, hne1]
  | 3 => left; rfl
  | 4 =>
    by_cases hle : val ≤ 2147483647
    · left
      simp [Elixir.Cordial.Wire.HTTP2.«setting_name/1»,
        Elixir.Cordial.Wire.HTTP2.«validate_setting_value/2»,
        show (val : Int) ≤ 2147483647 by omega]
    · right
      refine ⟨.tuple #[.atom "invalid_setting_value", .atom "initial_window_size", .integer val], ?_⟩
      simp [Elixir.Cordial.Wire.HTTP2.«setting_name/1»,
        Elixir.Cordial.Wire.HTTP2.«validate_setting_value/2»,
        Elixir.Cordial.Error.«new/2», errTerm, show ¬ (val : Int) ≤ 2147483647 by omega]
  | 5 =>
    by_cases hrange : 16384 ≤ val ∧ val ≤ 16777215
    · left
      simp [Elixir.Cordial.Wire.HTTP2.«setting_name/1»,
        Elixir.Cordial.Wire.HTTP2.«validate_setting_value/2»,
        show (16384 : Int) ≤ (val : Int) by omega, show (val : Int) ≤ 16777215 by omega]
    · right
      refine ⟨.tuple #[.atom "invalid_setting_value", .atom "max_frame_size", .integer val], ?_⟩
      by_cases hlo : (16384 : Int) ≤ (val : Int)
      · have hhi : ¬ (val : Int) ≤ 16777215 := by omega
        simp [Elixir.Cordial.Wire.HTTP2.«setting_name/1»,
          Elixir.Cordial.Wire.HTTP2.«validate_setting_value/2»,
          Elixir.Cordial.Error.«new/2», errTerm, hlo, hhi]
      · simp [Elixir.Cordial.Wire.HTTP2.«setting_name/1»,
          Elixir.Cordial.Wire.HTTP2.«validate_setting_value/2»,
          Elixir.Cordial.Error.«new/2», errTerm, hlo]
  | 6 => left; rfl
  | 0 => left; rfl
  | n + 7 => left; rfl

private theorem validate_settings_payload_cases :
    ∀ n : Nat, ∀ bs : List UInt8, bs.length = n → bs.length % 6 = 0 →
      Elixir.Cordial.Wire.HTTP2.«validate_settings_payload/1» (bin bs) = .ok (.atom "ok") ∨
      ∃ detail : Lynx.Term,
        Elixir.Cordial.Wire.HTTP2.«validate_settings_payload/1» (bin bs) = .ok (errTerm detail) := by
  intro n
  refine Nat.strongRecOn n fun n ih bs hlen hmod6 => ?_
  cases bs with
  | nil =>
    left
    unfold Elixir.Cordial.Wire.HTTP2.«validate_settings_payload/1»
    simp [matchEnd_empty]
  | cons b rest0 =>
    let full := b :: rest0
    have hfull_len : full.length = n := hlen
    have hfull_mod : full.length % 6 = 0 := hmod6
    have hge6 : 6 ≤ full.length := by
      have hpos : 0 < full.length := by simp [full]
      omega
    let h0 := full.take 2
    let s1 := full.drop 2
    let h1 := s1.take 4
    let rem := s1.drop 4
    have hh0 : h0.length = 2 := by simp [h0]; omega
    have hs1 : s1.length + 2 = full.length := by simp [s1]; omega
    have hh1 : h1.length = 4 := by simp [h1]; omega
    have hrem : rem.length + 6 = full.length := by simp [rem, s1]; omega
    have eq0 : h0 ++ s1 = full := List.take_append_drop 2 full
    have eq1 : h1 ++ rem = s1 := List.take_append_drop 4 s1
    let id : Nat := h0.foldl (fun v x => v * 256 + x.toNat) 0
    let val : Nat := h1.foldl (fun v x => v * 256 + x.toNat) 0
    have hmi0 : matchInteger (bin full) (.integer 16) 1 Bool.false Bool.false =
        some (.integer id, bin s1) := by
      have h := matchInteger_bytes h0 s1 (valid_aligned _) 16 (by omega)
      simpa only [bin, eq0] using h
    have hmi1 : matchInteger (bin s1) (.integer 32) 1 Bool.false Bool.false =
        some (.integer val, bin rem) := by
      have h := matchInteger_bytes h1 rem (valid_aligned _) 32 (by omega)
      simpa only [bin, eq1] using h
    have hmt := matchTail_aligned rem
    have hnot_end : matchEnd (bin full) = Bool.false := by
      have hpos : (ByteArray.mk full.toArray).size ≠ 0 := by simp [ByteArray.size, full]
      simp [bin, matchEnd, bitSize, hpos]
      omega
    have hstep :
        Elixir.Cordial.Wire.HTTP2.«validate_settings_payload/1» (bin full) =
        (do
          let name ← Elixir.Cordial.Wire.HTTP2.«setting_name/1» (.integer id)
          let res ← Elixir.Cordial.Wire.HTTP2.«validate_setting_value/2» name (.integer val)
          match res with
          | .atom "ok" => Elixir.Cordial.Wire.HTTP2.«validate_settings_payload/1» (bin rem)
          | err@(.tuple ⟨[.atom "error", _]⟩) => pure err
          | x => Except.error (.error (.tuple #[.atom "case_clause", x]))) := by
      conv => lhs; unfold Elixir.Cordial.Wire.HTTP2.«validate_settings_payload/1»
      simp only [hnot_end, hmi0, hmi1, hmt, extract, bind, Except.bind]
      rfl
    rw [hstep]
    rcases validate_setting_value_cases id val with hok | ⟨detail, herr⟩
    · have hok' :
          (do
            let name ← Elixir.Cordial.Wire.HTTP2.«setting_name/1» (.integer id)
            let res ← Elixir.Cordial.Wire.HTTP2.«validate_setting_value/2» name (.integer val)
            match res with
            | .atom "ok" => Elixir.Cordial.Wire.HTTP2.«validate_settings_payload/1» (bin rem)
            | err@(.tuple ⟨[.atom "error", _]⟩) => pure err
            | x => Except.error (.error (.tuple #[.atom "case_clause", x]))) =
          Elixir.Cordial.Wire.HTTP2.«validate_settings_payload/1» (bin rem) := by
        cases hn : Elixir.Cordial.Wire.HTTP2.«setting_name/1» (.integer id) with
        | error e => simp [hn] at hok
        | ok nm =>
          simp [hn] at hok ⊢
          rw [hok]
          rfl
      rw [hok']
      exact ih rem.length (by omega) rem rfl (by omega)
    · right
      refine ⟨detail, ?_⟩
      cases hn : Elixir.Cordial.Wire.HTTP2.«setting_name/1» (.integer id) with
      | error e => simp [hn] at herr
      | ok nm =>
        simp [hn] at herr ⊢
        rw [herr]
        rfl

private theorem decode_type_cases (tc : Nat) :
    ∃ ty : Lynx.Term,
      Elixir.Cordial.Wire.HTTP2.«decode_type/1» (.integer tc) = .ok ty ∧
      (ty = .atom "data" ∨ ty = .atom "headers" ∨ ty = .atom "priority" ∨
       ty = .atom "rst_stream" ∨ ty = .atom "settings" ∨ ty = .atom "push_promise" ∨
       ty = .atom "ping" ∨ ty = .atom "goaway" ∨ ty = .atom "window_update" ∨
       ty = .atom "continuation" ∨ ty = .tuple #[.atom "unknown", .integer tc]) := by
  match tc with
  | 0 => exact ⟨.atom "data", rfl, Or.inl rfl⟩
  | 1 => exact ⟨.atom "headers", rfl, Or.inr (Or.inl rfl)⟩
  | 2 => exact ⟨.atom "priority", rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  | 3 => exact ⟨.atom "rst_stream", rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  | 4 => exact ⟨.atom "settings", rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  | 5 => exact ⟨.atom "push_promise", rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
  | 6 => exact ⟨.atom "ping", rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩
  | 7 => exact ⟨.atom "goaway", rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))⟩
  | 8 => exact ⟨.atom "window_update", rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))⟩
  | 9 => exact ⟨.atom "continuation", rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))⟩
  | n + 10 =>
    exact ⟨.tuple #[.atom "unknown", .integer (n + 10)], rfl,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))⟩

private theorem validate_stream_id_cases (ty : Lynx.Term) (tc sid : Nat)
    (hty : ty = .atom "data" ∨ ty = .atom "headers" ∨ ty = .atom "priority" ∨
           ty = .atom "rst_stream" ∨ ty = .atom "settings" ∨ ty = .atom "push_promise" ∨
           ty = .atom "ping" ∨ ty = .atom "goaway" ∨ ty = .atom "window_update" ∨
           ty = .atom "continuation" ∨ ty = .tuple #[.atom "unknown", .integer tc]) :
    Elixir.Cordial.Wire.HTTP2.«validate_stream_id/2» ty (.integer sid) = .ok (.atom "ok") ∨
    ∃ detail : Lynx.Term,
      Elixir.Cordial.Wire.HTTP2.«validate_stream_id/2» ty (.integer sid) = .ok (errTerm detail) := by
  cases sid with
  | zero =>
    rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (left; rfl) | (right; exact ⟨_, rfl⟩)
  | succ k =>
    rcases hty with h | h | h | h | h | h | h | h | h | h | h
    all_goals
      first
      | (left; subst h; unfold Elixir.Cordial.Wire.HTTP2.«validate_stream_id/2»;
          split <;> first | (rename_i heq; injection heq with heq; omega) | (simp [Lynx.Term.isMember]; done))
      | (right; refine ⟨.tuple #[.atom "invalid_stream_id", ty, .integer (k + 1)], ?_⟩;
          subst h; unfold Elixir.Cordial.Wire.HTTP2.«validate_stream_id/2»;
          split <;> first | (rename_i heq; injection heq with heq; omega) |
            (simp [Lynx.Term.isMember, Elixir.Cordial.Error.«new/2», errTerm]; done))

private theorem validate_header_length_cases (ty : Lynx.Term) (tc fl len : Nat)
    (hty : ty = .atom "data" ∨ ty = .atom "headers" ∨ ty = .atom "priority" ∨
           ty = .atom "rst_stream" ∨ ty = .atom "settings" ∨ ty = .atom "push_promise" ∨
           ty = .atom "ping" ∨ ty = .atom "goaway" ∨ ty = .atom "window_update" ∨
           ty = .atom "continuation" ∨ ty = .tuple #[.atom "unknown", .integer tc]) :
    (Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» ty (.integer fl) (.integer len) = .ok (.atom "ok") ∧
      (ty = .atom "settings" →
        Elixir.Cordial.Wire.HTTP2.«flag_set?/2» (.integer fl) (.integer 1) = .ok (.atom "false") →
        len % 6 = 0) ∧
      (ty = .atom "window_update" → len = 4)) ∨
    ∃ detail : Lynx.Term,
      Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» ty (.integer fl) (.integer len) = .ok (errTerm detail) := by
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- data
    unfold Elixir.Cordial.Wire.HTTP2.«validate_header_length/3»
    rcases flag_set_cases fl 8 with hpad | hnopad
    · by_cases hlt1 : len < 1
      · right
        refine ⟨.atom "invalid_http2_padding", ?_⟩
        simp [hpad, show (len : Int) < 1 by omega, Elixir.Cordial.Error.«new/2», errTerm]
      · left
        refine ⟨?_, (fun h _ => by simp at h), (fun h => by simp at h)⟩
        simp [hpad, show ¬ (len : Int) < 1 by omega]
    · left
      refine ⟨?_, (fun h _ => by simp at h), (fun h => by simp at h)⟩
      simp [hnopad]
  · -- headers
    unfold Elixir.Cordial.Wire.HTTP2.«validate_header_length/3»
    rcases flag_set_cases fl 8 with hpad | hnopad <;>
      rcases flag_set_cases fl 32 with hpr | hnopr
    · by_cases hge : 6 ≤ len
      · left; exact ⟨by simp [hpad, hpr, show (6 : Int) ≤ (len : Int) by omega], (fun h _ => by simp at h), (fun h => by simp at h)⟩
      · right; exact ⟨.atom "invalid_http2_padding", by simp [hpad, hpr, show ¬ (6 : Int) ≤ (len : Int) by omega, Elixir.Cordial.Error.«new/2», errTerm]⟩
    · by_cases hge : 1 ≤ len
      · left; exact ⟨by simp [hpad, hnopr, show (1 : Int) ≤ (len : Int) by omega], (fun h _ => by simp at h), (fun h => by simp at h)⟩
      · right; exact ⟨.atom "invalid_http2_padding", by simp [hpad, hnopr, show ¬ (1 : Int) ≤ (len : Int) by omega, Elixir.Cordial.Error.«new/2», errTerm]⟩
    · by_cases hge : 5 ≤ len
      · left; exact ⟨by simp [hnopad, hpr, show (5 : Int) ≤ (len : Int) by omega], (fun h _ => by simp at h), (fun h => by simp at h)⟩
      · right; exact ⟨.atom "invalid_headers_length", by simp [hnopad, hpr, show ¬ (5 : Int) ≤ (len : Int) by omega, Elixir.Cordial.Error.«new/2», errTerm]⟩
    · left; exact ⟨by simp [hnopad, hnopr], (fun h _ => by simp at h), (fun h => by simp at h)⟩
  · -- priority
    unfold Elixir.Cordial.Wire.HTTP2.«validate_header_length/3»
    match len with
    | 5 => left; exact ⟨rfl, (fun h _ => by simp at h), (fun h => by simp at h)⟩
    | 0 => right; exact ⟨.atom "invalid_priority_length", rfl⟩
    | 1 => right; exact ⟨.atom "invalid_priority_length", rfl⟩
    | 2 => right; exact ⟨.atom "invalid_priority_length", rfl⟩
    | 3 => right; exact ⟨.atom "invalid_priority_length", rfl⟩
    | 4 => right; exact ⟨.atom "invalid_priority_length", rfl⟩
    | _ + 6 => right; exact ⟨.atom "invalid_priority_length", rfl⟩
  · -- rst_stream
    unfold Elixir.Cordial.Wire.HTTP2.«validate_header_length/3»
    match len with
    | 4 => left; exact ⟨rfl, (fun h _ => by simp at h), (fun h => by simp at h)⟩
    | 0 => right; exact ⟨.atom "invalid_rst_stream", rfl⟩
    | 1 => right; exact ⟨.atom "invalid_rst_stream", rfl⟩
    | 2 => right; exact ⟨.atom "invalid_rst_stream", rfl⟩
    | 3 => right; exact ⟨.atom "invalid_rst_stream", rfl⟩
    | _ + 5 => right; exact ⟨.atom "invalid_rst_stream", rfl⟩
  · -- settings
    unfold Elixir.Cordial.Wire.HTTP2.«validate_header_length/3»
    rcases flag_set_cases fl 1 with hack | hnoack
    · by_cases hl0 : len = 0
      · left
        subst hl0
        refine ⟨by simp [hack], (fun _ hcontra => by simp [hack] at hcontra), (fun h => by simp at h)⟩
      · right
        refine ⟨.atom "invalid_settings_ack", ?_⟩
        simp [hack, show len ≠ 0 by omega, Elixir.Cordial.Error.«new/2», errTerm]
    · by_cases hm6 : len % 6 = 0
      · left
        exact ⟨by simp [hnoack, show (len : Int) % 6 = 0 by omega], (fun _ _ => hm6), (fun h => by simp at h)⟩
      · right
        refine ⟨.atom "invalid_settings_length", ?_⟩
        simp [hnoack, show (len : Int) % 6 ≠ 0 by omega, Elixir.Cordial.Error.«new/2», errTerm]
  · -- push_promise
    unfold Elixir.Cordial.Wire.HTTP2.«validate_header_length/3»
    rcases flag_set_cases fl 8 with hpad | hnopad
    · by_cases hge : 5 ≤ len
      · left; exact ⟨by simp [hpad, show (5 : Int) ≤ (len : Int) by omega], (fun h _ => by simp at h), (fun h => by simp at h)⟩
      · right; exact ⟨.atom "invalid_http2_padding", by simp [hpad, show ¬ (5 : Int) ≤ (len : Int) by omega, Elixir.Cordial.Error.«new/2», errTerm]⟩
    · by_cases hge : 4 ≤ len
      · left; exact ⟨by simp [hnopad, show (4 : Int) ≤ (len : Int) by omega], (fun h _ => by simp at h), (fun h => by simp at h)⟩
      · right; exact ⟨.atom "invalid_push_promise_length", by simp [hnopad, show ¬ (4 : Int) ≤ (len : Int) by omega, Elixir.Cordial.Error.«new/2», errTerm]⟩
  · -- ping
    unfold Elixir.Cordial.Wire.HTTP2.«validate_header_length/3»
    match len with
    | 8 => left; exact ⟨rfl, (fun h _ => by simp at h), (fun h => by simp at h)⟩
    | 0 => right; exact ⟨.atom "invalid_ping_length", rfl⟩
    | 1 => right; exact ⟨.atom "invalid_ping_length", rfl⟩
    | 2 => right; exact ⟨.atom "invalid_ping_length", rfl⟩
    | 3 => right; exact ⟨.atom "invalid_ping_length", rfl⟩
    | 4 => right; exact ⟨.atom "invalid_ping_length", rfl⟩
    | 5 => right; exact ⟨.atom "invalid_ping_length", rfl⟩
    | 6 => right; exact ⟨.atom "invalid_ping_length", rfl⟩
    | 7 => right; exact ⟨.atom "invalid_ping_length", rfl⟩
    | _ + 9 => right; exact ⟨.atom "invalid_ping_length", rfl⟩
  · -- goaway
    unfold Elixir.Cordial.Wire.HTTP2.«validate_header_length/3»
    by_cases h8 : 8 ≤ len
    · left; exact ⟨by simp [show (8 : Int) ≤ (len : Int) by omega], (fun h _ => by simp at h), (fun h => by simp at h)⟩
    · right; exact ⟨.atom "invalid_goaway", by simp [show ¬ (8 : Int) ≤ (len : Int) by omega, Elixir.Cordial.Error.«new/2», errTerm]⟩
  · -- window_update
    unfold Elixir.Cordial.Wire.HTTP2.«validate_header_length/3»
    match len with
    | 4 => left; exact ⟨rfl, (fun h _ => by simp at h), (fun _ => rfl)⟩
    | 0 => right; exact ⟨.atom "invalid_window_update", rfl⟩
    | 1 => right; exact ⟨.atom "invalid_window_update", rfl⟩
    | 2 => right; exact ⟨.atom "invalid_window_update", rfl⟩
    | 3 => right; exact ⟨.atom "invalid_window_update", rfl⟩
    | _ + 5 => right; exact ⟨.atom "invalid_window_update", rfl⟩
  · -- continuation
    left; exact ⟨rfl, (fun h _ => by simp at h), (fun h => by simp at h)⟩
  · -- unknown
    left; exact ⟨rfl, (fun h _ => by simp at h), (fun h => by simp at h)⟩

private theorem validate_payload_cases (ty : Lynx.Term) (tc fl : Nat) (bs : List UInt8)
    (hty : ty = .atom "data" ∨ ty = .atom "headers" ∨ ty = .atom "priority" ∨
           ty = .atom "rst_stream" ∨ ty = .atom "settings" ∨ ty = .atom "push_promise" ∨
           ty = .atom "ping" ∨ ty = .atom "goaway" ∨ ty = .atom "window_update" ∨
           ty = .atom "continuation" ∨ ty = .tuple #[.atom "unknown", .integer tc])
    (hset_mod6 : ty = .atom "settings" →
      Elixir.Cordial.Wire.HTTP2.«flag_set?/2» (.integer fl) (.integer 1) = .ok (.atom "false") →
      bs.length % 6 = 0)
    (hwu4 : ty = .atom "window_update" → bs.length = 4) :
    Elixir.Cordial.Wire.HTTP2.«validate_payload/3» ty (.integer fl) (bin bs) = .ok (.atom "ok") ∨
    ∃ detail : Lynx.Term,
      Elixir.Cordial.Wire.HTTP2.«validate_payload/3» ty (.integer fl) (bin bs) = .ok (errTerm detail) := by
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- data
    unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»
    rcases flag_set_cases fl 8 with hpad | hnopad
    · rcases strip_padding_cases bs with ⟨d, hok⟩ | herr
      · left; simp [hpad, hok]
      · right; exact ⟨.atom "invalid_http2_padding", by simp [hpad, herr, errTerm]⟩
    · left; simp [hnopad]
  · -- headers
    unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»
    rcases flag_set_cases fl 8 with hpad | hnopad <;>
      rcases flag_set_cases fl 32 with hpr | hnopr
    · rcases strip_padding_cases bs with ⟨d, hok⟩ | herr
      · rcases strip_priority_true_cases d with ⟨d2, hok2⟩ | herr2
        · left; simp [hpad, hpr, hok, hok2]
        · right; exact ⟨.atom "invalid_http2_padding", by simp [hpad, hpr, hok, herr2, errTerm]⟩
      · right; exact ⟨.atom "invalid_http2_padding", by simp [hpad, hpr, herr, errTerm]⟩
    · rcases strip_padding_cases bs with ⟨d, hok⟩ | herr
      · left; simp [hpad, hnopr, hok, Elixir.Cordial.Wire.HTTP2.«strip_priority/2»]
      · right; exact ⟨.atom "invalid_http2_padding", by simp [hpad, hnopr, herr, errTerm]⟩
    · rcases strip_priority_true_cases bs with ⟨d2, hok2⟩ | herr2
      · left; simp [hnopad, hpr, hok2]
      · right; exact ⟨.atom "invalid_http2_padding", by simp [hnopad, hpr, herr2, errTerm]⟩
    · left; simp [hnopad, hnopr, Elixir.Cordial.Wire.HTTP2.«strip_priority/2»]
  · -- priority
    left; rfl
  · -- rst_stream
    left; rfl
  · -- settings
    unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»
    rcases flag_set_cases fl 1 with hack | hnoack
    · left; simp [hack]
    · have hm6 := hset_mod6 rfl hnoack
      rcases validate_settings_payload_cases bs.length bs rfl hm6 with hok | ⟨d, herr⟩
      · left; simp [hnoack, hok]
      · right; exact ⟨d, by simp [hnoack, herr, errTerm]⟩
  · -- push_promise
    unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»
    rcases flag_set_cases fl 8 with hpad | hnopad
    · rcases strip_padding_cases bs with ⟨d, hok⟩ | herr
      · by_cases h4 : 4 ≤ d.length
        · left; simp [hpad, hok, show (4 : Int) ≤ (d.length : Int) by omega]
        · right; exact ⟨.atom "invalid_http2_padding", by simp [hpad, hok, show ¬ (4 : Int) ≤ (d.length : Int) by omega, Elixir.Cordial.Error.«new/2», errTerm]⟩
      · right; exact ⟨.atom "invalid_http2_padding", by simp [hpad, herr, errTerm]⟩
    · left; simp [hnopad]
  · -- ping
    left; rfl
  · -- goaway
    left; rfl
  · -- window_update
    have hlen4 : bs.length = 4 := hwu4 rfl
    let bits := toBits ⟨bs.toArray⟩ 0
    have hblen : bits.length = 32 := by simp [bits, toBits_length_aligned, ByteArray.size, hlen4]
    have hbin_eq : bin bs = ofBits bits := (ofBits_toBits_aligned ⟨bs.toArray⟩).symm
    have hm0 : matchInteger (ofBits bits) (.integer 1) 1 Bool.false Bool.false =
        some (.integer (decodeInteger (bits.take 1) Bool.false), ofBits (bits.drop 1)) :=
      matchInteger_take bits 1 (by omega)
    have hm1 : matchInteger (ofBits (bits.drop 1)) (.integer 31) 1 Bool.false Bool.false =
        some (.integer (decodeInteger ((bits.drop 1).take 31) Bool.false), ofBits ((bits.drop 1).drop 31)) :=
      matchInteger_take (bits.drop 1) 31 (by simp [hblen])
    have hme : matchEnd (ofBits ((bits.drop 1).drop 31)) = Bool.true := by
      rw [matchEnd_bits]; simp [hblen]
    let inc : Nat := decodeInteger ((bits.drop 1).take 31) Bool.false
    have hwu_step :
        Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom "window_update") (.integer fl) (ofBits bits) =
          extract (matchInteger (ofBits bits) (.integer 1) 1 Bool.false Bool.false)
            (fun _ r1 => extract (matchInteger r1 (.integer 31) 1 Bool.false Bool.false)
              (fun inc' r2 => match matchEnd r2 with
                | Bool.true => Lynx.Except.guard (Erlang.erlang.«>/2» inc' (.integer 0))
                    (fun _ => pure (.atom "ok"))
                    (fun _ => do
                      let e ← Elixir.Cordial.Error.«new/2» (.atom "invalid_frame") (.atom "invalid_window_update")
                      pure (.tuple #[.atom "error", e]))
                | _ => do
                  let e ← Elixir.Cordial.Error.«new/2» (.atom "invalid_frame") (.atom "invalid_window_update")
                  pure (.tuple #[.atom "error", e]))
              (fun _ => do
                let e ← Elixir.Cordial.Error.«new/2» (.atom "invalid_frame") (.atom "invalid_window_update")
                pure (.tuple #[.atom "error", e])))
            (fun _ => do
              let e ← Elixir.Cordial.Error.«new/2» (.atom "invalid_frame") (.atom "invalid_window_update")
              pure (.tuple #[.atom "error", e])) := rfl
    rw [hbin_eq, hwu_step, hm0]
    simp only [extract, hm1, hme]
    by_cases hpos : 0 < decodeInteger (List.take 31 bits.tail) false
    · left; simp [hpos]
    · right; exact ⟨.atom "invalid_window_update", by simp [hpos, Elixir.Cordial.Error.«new/2», errTerm]⟩
  · -- continuation
    left; rfl
  · -- unknown
    left; rfl

private theorem http2_take_spec (bs : List UInt8) (max : Nat) :
    (∃ (frame : Lynx.Term) (rest : List UInt8),
      rest.length < bs.length ∧
      Elixir.Cordial.Wire.HTTP2.«take_raw/2» (bin bs) (.integer max) =
        .ok (.tuple #[.atom "ok", frame, bin rest]) ∧
      ∀ tail : List UInt8,
        Elixir.Cordial.Wire.HTTP2.«take_raw/2» (bin (bs ++ tail)) (.integer max) =
          .ok (.tuple #[.atom "ok", frame, bin (rest ++ tail)])) ∨
    Elixir.Cordial.Wire.HTTP2.«take_raw/2» (bin bs) (.integer max) =
      .ok (.tuple #[.atom "more", bin bs]) ∨
    (∃ detail : Lynx.Term,
      Elixir.Cordial.Wire.HTTP2.«take_raw/2» (bin bs) (.integer max) = .ok (errTerm detail) ∧
      ∀ tail : List UInt8,
        Elixir.Cordial.Wire.HTTP2.«take_raw/2» (bin (bs ++ tail)) (.integer max) =
          .ok (errTerm detail)) := by
  by_cases hlt9 : bs.length < 9
  · right; left
    simp [Elixir.Cordial.Wire.HTTP2.«take_raw/2», show (bs.length : Int) < 9 by omega]
  · let hdr := bs.take 9
    let r := bs.drop 9
    have hhdr_len : hdr.length = 9 := by simp [hdr]; omega
    have hsplit : hdr ++ r = bs := List.take_append_drop 9 bs
    have hr_len : r.length + 9 = bs.length := by
      have := congrArg List.length hsplit; rw [List.length_append, hhdr_len] at this; omega
    let hbits := toBits ⟨hdr.toArray⟩ 0
    have hhbits_len : hbits.length = 72 := by simp [hbits, toBits_length_aligned, ByteArray.size, hhdr_len]
    let len : Nat := decodeInteger (hbits.take 24) Bool.false
    let tc : Nat := decodeInteger ((hbits.drop 24).take 8) Bool.false
    let fl : Nat := decodeInteger ((hbits.drop 32).take 8) Bool.false
    let rbit : Nat := decodeInteger ((hbits.drop 40).take 1) Bool.false
    let sid : Nat := decodeInteger ((hbits.drop 41).take 31) Bool.false
    have hmatch_hdr : ∀ rem : List UInt8,
        let allBits := hbits ++ toBits ⟨rem.toArray⟩ 0
        bin (hdr ++ rem) = ofBits allBits ∧
        matchInteger (ofBits allBits) (.integer 24) 1 Bool.false Bool.false =
          some (.integer len, ofBits (hbits.drop 24 ++ toBits ⟨rem.toArray⟩ 0)) ∧
        matchInteger (ofBits (hbits.drop 24 ++ toBits ⟨rem.toArray⟩ 0)) (.integer 8) 1 Bool.false Bool.false =
          some (.integer tc, ofBits (hbits.drop 32 ++ toBits ⟨rem.toArray⟩ 0)) ∧
        matchInteger (ofBits (hbits.drop 32 ++ toBits ⟨rem.toArray⟩ 0)) (.integer 8) 1 Bool.false Bool.false =
          some (.integer fl, ofBits (hbits.drop 40 ++ toBits ⟨rem.toArray⟩ 0)) ∧
        matchInteger (ofBits (hbits.drop 40 ++ toBits ⟨rem.toArray⟩ 0)) (.integer 1) 1 Bool.false Bool.false =
          some (.integer rbit, ofBits (hbits.drop 41 ++ toBits ⟨rem.toArray⟩ 0)) ∧
        matchInteger (ofBits (hbits.drop 41 ++ toBits ⟨rem.toArray⟩ 0)) (.integer 31) 1 Bool.false Bool.false =
          some (.integer sid, bin rem) := by
      intro rem
      have hba : bin (hdr ++ rem) = ofBits (hbits ++ toBits ⟨rem.toArray⟩ 0) := by
        rw [← toBits_append_list hdr rem]; exact (ofBits_toBits_aligned _).symm
      refine ⟨hba, ?_, ?_, ?_, ?_, ?_⟩
      · have h := matchInteger_take (hbits ++ toBits ⟨rem.toArray⟩ 0) 24 (by simp [hhbits_len]; omega)
        rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)] at h
        exact h
      · have h := matchInteger_take (hbits.drop 24 ++ toBits ⟨rem.toArray⟩ 0) 8 (by simp [hhbits_len]; omega)
        rw [List.take_append_of_le_length (by simp [hhbits_len]),
            List.drop_append_of_le_length (by simp [hhbits_len]), List.drop_drop] at h
        simpa using h
      · have h := matchInteger_take (hbits.drop 32 ++ toBits ⟨rem.toArray⟩ 0) 8 (by simp [hhbits_len]; omega)
        rw [List.take_append_of_le_length (by simp [hhbits_len]),
            List.drop_append_of_le_length (by simp [hhbits_len]), List.drop_drop] at h
        simpa using h
      · have h := matchInteger_take (hbits.drop 40 ++ toBits ⟨rem.toArray⟩ 0) 1 (by simp [hhbits_len]; omega)
        rw [List.take_append_of_le_length (by simp [hhbits_len]),
            List.drop_append_of_le_length (by simp [hhbits_len]), List.drop_drop] at h
        simpa using h
      · have h := matchInteger_take (hbits.drop 41 ++ toBits ⟨rem.toArray⟩ 0) 31 (by simp [hhbits_len])
        rw [List.take_append_of_le_length (by simp [hhbits_len]),
            List.drop_append_of_le_length (by simp [hhbits_len]), List.drop_drop,
            show 31 + 41 = 72 from rfl,
            List.drop_eq_nil_of_le (show hbits.length ≤ 72 by omega), List.nil_append,
            ofBits_toBits_aligned] at h
        exact h
    rcases decode_type_cases tc with ⟨ty, hty, hty_cases⟩
    have hstep_take : ∀ rem : List UInt8,
        Elixir.Cordial.Wire.HTTP2.«take_raw/2» (bin (hdr ++ rem)) (.integer max) =
        (do
          let vh ← Elixir.Cordial.Wire.HTTP2.«validate_header/5» ty (.integer fl) (.integer sid) (.integer len) (.integer max)
          match vh with
          | .atom "ok" =>
            Elixir.Cordial.Wire.HTTP2.«take_payload/6» (bin (hdr ++ rem)) (bin rem) ty (.integer fl) (.integer sid) (.integer len)
          | err@(.tuple ⟨[.atom "error", _]⟩) => pure err
          | x => Except.error (.error (.tuple #[.atom "case_clause", x]))) := by
      intro rem
      have ⟨hba, hm0, hm1, hm2, hm3, hm4⟩ := hmatch_hdr rem
      have hmt := matchTail_aligned rem
      have hnot9 : ¬ ((hdr.length : Int) + (rem.length : Int)) < 9 := by omega
      unfold Elixir.Cordial.Wire.HTTP2.«take_raw/2»
      simp only [is_binary_bin, byte_size_bin, List.length_append, Int.natCast_add,
        Erlang.erlang.«is_integer/1», Lynx.Except.guard, Lynx.Except.andAlso,
        Lynx.Except.tryWith, Lynx.Term.true, bind, Except.bind, pure, Except.pure]
      have hmax0 : (0 : Int) ≤ (max : Int) := Int.natCast_nonneg max
      simp [hmax0, hnot9]
      rw [hba, hm0]
      simp only [extract, hm1, hm2, hm3, hm4, hmt, hty, ← hba]
      rfl
    have hbs_eq : bin bs = bin (hdr ++ r) := by rw [hsplit]
    have hbst_eq : ∀ tail, bin (bs ++ tail) = bin (hdr ++ (r ++ tail)) := by
      intro tail; rw [← hsplit, List.append_assoc]
    -- Case split on validate_header
    by_cases hbig : max < len
    · right; right
      refine ⟨.atom "frame_too_large", ?_, ?_⟩
      · rw [hbs_eq, hstep_take r]
        simp [Elixir.Cordial.Wire.HTTP2.«validate_header/5», show (max : Int) < (len : Int) by omega,
          Elixir.Cordial.Error.«new/2», errTerm]
      · intro tail
        rw [hbst_eq tail, hstep_take (r ++ tail)]
        simp [Elixir.Cordial.Wire.HTTP2.«validate_header/5», show (max : Int) < (len : Int) by omega,
          Elixir.Cordial.Error.«new/2», errTerm]
    · have hnot_big : ¬ (max : Int) < (len : Int) := by omega
      rcases validate_stream_id_cases ty tc sid hty_cases with hvsid_ok | ⟨detail, hvsid_err⟩
      · rcases validate_header_length_cases ty tc fl len hty_cases with ⟨hvhl_ok, hset_mod6, hwu4⟩ | ⟨detail, hvhl_err⟩
        · have hvh_ok :
              Elixir.Cordial.Wire.HTTP2.«validate_header/5» ty (.integer fl) (.integer sid) (.integer len) (.integer max) =
                .ok (.atom "ok") := by
            simp [Elixir.Cordial.Wire.HTTP2.«validate_header/5», hnot_big, hvsid_ok, hvhl_ok]
          by_cases hshort : r.length < len
          · right; left
            rw [hbs_eq, hstep_take r, hvh_ok]
            simp [Elixir.Cordial.Wire.HTTP2.«take_payload/6», show (r.length : Int) < (len : Int) by omega, ← hbs_eq]
          · have hle_r : len ≤ r.length := by omega
            let pay := r.take len
            let rem := r.drop len
            have hpay_len : pay.length = len := by simp [pay]; omega
            have hset_pay : ty = .atom "settings" →
                Elixir.Cordial.Wire.HTTP2.«flag_set?/2» (.integer fl) (.integer 1) = .ok (.atom "false") →
                pay.length % 6 = 0 := by rw [hpay_len]; exact hset_mod6
            have hwu_pay : ty = .atom "window_update" → pay.length = 4 := by
              rw [hpay_len]; exact hwu4
            rcases validate_payload_cases ty tc fl pay hty_cases hset_pay hwu_pay with hvp_ok | ⟨detail, hvp_err⟩
            · left
              let frame : Lynx.Term :=
                .map [(.atom "type", ty), (.atom "flags", .integer fl),
                  (.atom "stream_id", .integer sid), (.atom "payload", bin pay)]
              refine ⟨frame, rem, by simp [rem]; omega, ?_, ?_⟩
              · rw [hbs_eq, hstep_take r, hvh_ok]
                have hmb := matchBinary_prefix r len hle_r
                have hmt_rem := matchTail_aligned rem
                simp [Elixir.Cordial.Wire.HTTP2.«take_payload/6»,
                  show ¬ (r.length : Int) < (len : Int) by omega, hmb,
                  show r.take len = pay from rfl, show r.drop len = rem from rfl,
                  hmt_rem, extract, hvp_ok, frame]
              · intro tail
                rw [hbst_eq tail, hstep_take (r ++ tail), hvh_ok]
                have hmb := matchBinary_prefix (r ++ tail) len (by simp; omega)
                have htake_t : (r ++ tail).take len = pay := List.take_append_of_le_length hle_r
                have hdrop_t : (r ++ tail).drop len = rem ++ tail := List.drop_append_of_le_length hle_r
                rw [htake_t, hdrop_t] at hmb
                have hmt_rem := matchTail_aligned (rem ++ tail)
                simp [Elixir.Cordial.Wire.HTTP2.«take_payload/6»,
                  show ¬ ((r.length : Int) + (tail.length : Int)) < (len : Int) by omega,
                  hmb, hmt_rem, extract, hvp_ok, frame]
            · right; right
              refine ⟨detail, ?_, ?_⟩
              · rw [hbs_eq, hstep_take r, hvh_ok]
                have hmb := matchBinary_prefix r len hle_r
                have hmt_rem := matchTail_aligned rem
                simp [Elixir.Cordial.Wire.HTTP2.«take_payload/6»,
                  show ¬ (r.length : Int) < (len : Int) by omega, hmb,
                  show r.take len = pay from rfl, show r.drop len = rem from rfl,
                  hmt_rem, extract, hvp_err, errTerm]
              · intro tail
                rw [hbst_eq tail, hstep_take (r ++ tail), hvh_ok]
                have hmb := matchBinary_prefix (r ++ tail) len (by simp; omega)
                have htake_t : (r ++ tail).take len = pay := List.take_append_of_le_length hle_r
                have hdrop_t : (r ++ tail).drop len = rem ++ tail := List.drop_append_of_le_length hle_r
                rw [htake_t, hdrop_t] at hmb
                have hmt_rem := matchTail_aligned (rem ++ tail)
                simp [Elixir.Cordial.Wire.HTTP2.«take_payload/6»,
                  show ¬ ((r.length : Int) + (tail.length : Int)) < (len : Int) by omega,
                  hmb, hmt_rem, extract, hvp_err, errTerm]
        · right; right
          have hvh_err :
              Elixir.Cordial.Wire.HTTP2.«validate_header/5» ty (.integer fl) (.integer sid) (.integer len) (.integer max) =
                .ok (errTerm detail) := by
            simp [Elixir.Cordial.Wire.HTTP2.«validate_header/5», hnot_big, hvsid_ok, hvhl_err, errTerm]
          refine ⟨detail, ?_, ?_⟩
          · rw [hbs_eq, hstep_take r, hvh_err]; rfl
          · intro tail; rw [hbst_eq tail, hstep_take (r ++ tail), hvh_err]; rfl
      · right; right
        have hvh_err :
            Elixir.Cordial.Wire.HTTP2.«validate_header/5» ty (.integer fl) (.integer sid) (.integer len) (.integer max) =
              .ok (errTerm detail) := by
          simp [Elixir.Cordial.Wire.HTTP2.«validate_header/5», hnot_big, hvsid_err, errTerm]
        refine ⟨detail, ?_, ?_⟩
        · rw [hbs_eq, hstep_take r, hvh_err]; rfl
        · intro tail; rw [hbst_eq tail, hstep_take (r ++ tail), hvh_err]; rfl

private theorem drain_spec (max : Nat) :
    ∀ n : Nat, ∀ bs : List UInt8, bs.length = n →
      (∃ (fs : List Lynx.Term) (rest : List UInt8),
        ∀ acc : List Lynx.Term,
          Elixir.Cordial.Wire.HTTP2.«drain/3» (bin bs) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "ok", Lynx.Term.list (fs ++ acc), bin rest])) ∨
      (∃ (fs : List Lynx.Term) (detail : Lynx.Term),
        ∀ acc : List Lynx.Term,
          Elixir.Cordial.Wire.HTTP2.«drain/3» (bin bs) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "error", Lynx.Term.list (fs ++ acc), errObj detail])) := by
  intro n
  refine Nat.strongRecOn n fun n ih bs hlen => ?_
  rcases http2_take_spec bs max with ⟨frame, rest, hlt, hok, _⟩ | hmore | ⟨detail, herr, _⟩
  · have hlt' : rest.length < n := by omega
    rcases ih rest.length hlt' rest rfl with ⟨fs, rem, hrem⟩ | ⟨fs, detail, herr⟩
    · left
      refine ⟨fs ++ [frame], rem, fun acc => ?_⟩
      rw [Elixir.Cordial.Wire.HTTP2.«drain/3»]
      simp only [hok, bind, Except.bind]
      change Elixir.Cordial.Wire.HTTP2.«drain/3» (bin rest) (.integer max) (Lynx.Term.list (frame :: acc)) = _
      rw [hrem (frame :: acc)]
      simp only [List.append_assoc, List.singleton_append]
    · right
      refine ⟨fs ++ [frame], detail, fun acc => ?_⟩
      rw [Elixir.Cordial.Wire.HTTP2.«drain/3»]
      simp only [hok, bind, Except.bind]
      change Elixir.Cordial.Wire.HTTP2.«drain/3» (bin rest) (.integer max) (Lynx.Term.list (frame :: acc)) = _
      rw [herr (frame :: acc)]
      simp only [List.append_assoc, List.singleton_append]
  · left
    refine ⟨[], bs, fun acc => ?_⟩
    rw [Elixir.Cordial.Wire.HTTP2.«drain/3»]
    simp only [hmore, bind, Except.bind, pure, Except.pure, List.nil_append]
  · right
    refine ⟨[], detail, fun acc => ?_⟩
    rw [Elixir.Cordial.Wire.HTTP2.«drain/3»]
    simp only [herr, errTerm, bind, Except.bind, pure, Except.pure, List.nil_append]

private theorem drain_frag (max : Nat) (b : List UInt8) :
    ∀ n : Nat, ∀ a : List UInt8, a.length = n →
      ∀ acc : List Lynx.Term,
        (∃ (fs1 fs2 : List Lynx.Term) (r1 r2 : List UInt8),
          Elixir.Cordial.Wire.HTTP2.«drain/3» (bin a) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "ok", Lynx.Term.list (fs1 ++ acc), bin r1]) ∧
          Elixir.Cordial.Wire.HTTP2.«drain/3» (bin (r1 ++ b)) (.integer max) (Lynx.Term.list []) =
            .ok (.tuple #[.atom "ok", Lynx.Term.list fs2, bin r2]) ∧
          Elixir.Cordial.Wire.HTTP2.«drain/3» (bin (a ++ b)) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "ok", Lynx.Term.list (fs2 ++ fs1 ++ acc), bin r2])) ∨
        (∃ (fs1 fs2 : List Lynx.Term) (r1 : List UInt8) (detail : Lynx.Term),
          Elixir.Cordial.Wire.HTTP2.«drain/3» (bin a) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "ok", Lynx.Term.list (fs1 ++ acc), bin r1]) ∧
          Elixir.Cordial.Wire.HTTP2.«drain/3» (bin (r1 ++ b)) (.integer max) (Lynx.Term.list []) =
            .ok (.tuple #[.atom "error", Lynx.Term.list fs2, errObj detail]) ∧
          Elixir.Cordial.Wire.HTTP2.«drain/3» (bin (a ++ b)) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "error", Lynx.Term.list (fs2 ++ fs1 ++ acc), errObj detail])) ∨
        (∃ (fs1 : List Lynx.Term) (detail : Lynx.Term),
          Elixir.Cordial.Wire.HTTP2.«drain/3» (bin a) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "error", Lynx.Term.list (fs1 ++ acc), errObj detail]) ∧
          Elixir.Cordial.Wire.HTTP2.«drain/3» (bin (a ++ b)) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "error", Lynx.Term.list (fs1 ++ acc), errObj detail])) := by
  intro n
  refine Nat.strongRecOn n fun n ih a hlen acc => ?_
  rcases http2_take_spec a max with ⟨frame, rest, hlt, hok, hok_app⟩ | hmore | ⟨detail, herr, herr_app⟩
  · have hlt' : rest.length < n := by omega
    have hstep_a :
        Elixir.Cordial.Wire.HTTP2.«drain/3» (bin a) (.integer max) (Lynx.Term.list acc) =
        Elixir.Cordial.Wire.HTTP2.«drain/3» (bin rest) (.integer max) (Lynx.Term.list (frame :: acc)) := by
      rw [Elixir.Cordial.Wire.HTTP2.«drain/3»]; simp only [hok, bind, Except.bind]
    have hstep_ab :
        Elixir.Cordial.Wire.HTTP2.«drain/3» (bin (a ++ b)) (.integer max) (Lynx.Term.list acc) =
        Elixir.Cordial.Wire.HTTP2.«drain/3» (bin (rest ++ b)) (.integer max) (Lynx.Term.list (frame :: acc)) := by
      rw [Elixir.Cordial.Wire.HTTP2.«drain/3»]; simp only [hok_app b, bind, Except.bind]
    rcases ih rest.length hlt' rest rfl (frame :: acc) with
      ⟨fs1, fs2, r1, r2, ha, hb, hab⟩ | ⟨fs1, fs2, r1, detail, ha, hb, hab⟩ | ⟨fs1, detail, ha, hab⟩
    · left
      refine ⟨fs1 ++ [frame], fs2, r1, r2, ?_, hb, ?_⟩
      · rw [hstep_a, ha]; simp only [List.append_assoc, List.singleton_append]
      · rw [hstep_ab, hab]; simp only [List.append_assoc, List.singleton_append]
    · right; left
      refine ⟨fs1 ++ [frame], fs2, r1, detail, ?_, hb, ?_⟩
      · rw [hstep_a, ha]; simp only [List.append_assoc, List.singleton_append]
      · rw [hstep_ab, hab]; simp only [List.append_assoc, List.singleton_append]
    · right; right
      refine ⟨fs1 ++ [frame], detail, ?_, ?_⟩
      · rw [hstep_a, ha]; simp only [List.append_assoc, List.singleton_append]
      · rw [hstep_ab, hab]; simp only [List.append_assoc, List.singleton_append]
  · have ha_more :
        Elixir.Cordial.Wire.HTTP2.«drain/3» (bin a) (.integer max) (Lynx.Term.list acc) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list ([] ++ acc), bin a]) := by
      rw [Elixir.Cordial.Wire.HTTP2.«drain/3»]
      simp only [hmore, bind, Except.bind, pure, Except.pure, List.nil_append]
    rcases drain_spec max (a ++ b).length (a ++ b) rfl with ⟨fs2, r2, hrem⟩ | ⟨fs2, detail, herr⟩
    · left
      refine ⟨[], fs2, a, r2, ha_more, ?_, ?_⟩
      · simpa using hrem []
      · simpa using hrem acc
    · right; left
      refine ⟨[], fs2, a, detail, ha_more, ?_, ?_⟩
      · simpa using herr []
      · simpa using herr acc
  · right; right
    refine ⟨[], detail, ?_, ?_⟩
    · rw [Elixir.Cordial.Wire.HTTP2.«drain/3»]
      simp only [herr, errTerm, bind, Except.bind, pure, Except.pure, List.nil_append]
    · rw [Elixir.Cordial.Wire.HTTP2.«drain/3»]
      simp only [herr_app b, errTerm, bind, Except.bind, pure, Except.pure, List.nil_append]

private theorem feed_eq_drain (init chunk : List UInt8) (max : Nat) :
    Elixir.Cordial.Wire.HTTP2.«feed/3» (bin init) (bin chunk) (.integer max) =
      (do
        let res ← Elixir.Cordial.Wire.HTTP2.«drain/3» (bin (init ++ chunk)) (.integer max) Lynx.Term.nil
        match res with
        | .tuple ⟨[.atom "ok", rev, rest]⟩ => do
          let frames ← Erlang.lists.«reverse/1» rev
          pure (.tuple #[.atom "ok", frames, rest])
        | .tuple ⟨[.atom "error", rev, err]⟩ => do
          let frames ← Erlang.lists.«reverse/1» rev
          pure (.tuple #[.atom "error", frames, err])
        | other => Except.error (.error (.tuple #[.atom "case_clause", other]))) := by
  have hcat :
      (Except.bind (binarySegment (bin init) (.atom "all") 8)
        (fun s => Except.bind (binarySegment (bin chunk) (.atom "all") 8)
          (fun t => append s t))) = .ok (bin (init ++ chunk)) := by
    simp only [bin, binarySegment_aligned, Except.bind, append_bytes]
  simp [Elixir.Cordial.Wire.HTTP2.«feed/3», hcat]
  rfl

theorem http2_feed_total (initial max_size chunk : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«http2_feed_total:requires/3»
        initial max_size chunk = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«http2_feed_total:ensures/3»
        initial max_size chunk = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_feed_total:requires/3»] at requires
  rcases requires with ⟨⟨⟨hinit_bin, hchunk_bin⟩, hmax_int⟩, hmax0⟩
  cases initial <;> simp [Erlang.erlang.«is_binary/1»] at hinit_bin
  rename_i ibytes itrail ivalid
  have hit0 : itrail = 0 := by
    rcases itrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hinit_bin
  subst hit0
  cases chunk <;> simp [Erlang.erlang.«is_binary/1»] at hchunk_bin
  rename_i cbytes ctrail cvalid
  have hct0 : ctrail = 0 := by
    rcases ctrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hchunk_bin
  subst hct0
  cases max_size <;> simp [Erlang.erlang.«is_integer/1»] at hmax_int
  rename_i m
  simp at hmax0
  obtain ⟨mn, rfl⟩ := Int.eq_ofNat_of_zero_le hmax0
  rcases ibytes with ⟨⟨ibs⟩⟩
  rcases cbytes with ⟨⟨cbs⟩⟩
  have hfeed := feed_eq_drain ibs cbs mn
  rcases drain_spec mn (ibs ++ cbs).length (ibs ++ cbs) rfl with ⟨fs, rest, hrem⟩ | ⟨fs, detail, herr⟩
  · have hdrain : Elixir.Cordial.Wire.HTTP2.«drain/3» (bin (ibs ++ cbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", Lynx.Term.list fs, bin rest]) := by simpa using hrem []
    have hfeed_ok :
        Elixir.Cordial.Wire.HTTP2.«feed/3» (bin ibs) (bin cbs) (.integer mn) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list fs.reverse, bin rest]) := by
      rw [hfeed, hdrain]; simp [reverse1_list]
    simp only [Elixir.Cordial.HTTP2XPCLawsTest.«http2_feed_total:ensures/3»]
    change (do
      let lynxGenerated0 ← Elixir.Cordial.Wire.HTTP2.«feed/3» (bin ibs) (bin cbs) (.integer mn)
      _) = .ok Lynx.Term.true
    rw [hfeed_ok]
    simp
  · have hdrain : Elixir.Cordial.Wire.HTTP2.«drain/3» (bin (ibs ++ cbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list fs, errObj detail]) := by simpa using herr []
    have hfeed_err :
        Elixir.Cordial.Wire.HTTP2.«feed/3» (bin ibs) (bin cbs) (.integer mn) =
          .ok (.tuple #[.atom "error", Lynx.Term.list fs.reverse, errObj detail]) := by
      rw [hfeed, hdrain]; simp [reverse1_list]
    simp only [Elixir.Cordial.HTTP2XPCLawsTest.«http2_feed_total:ensures/3»]
    change (do
      let lynxGenerated0 ← Elixir.Cordial.Wire.HTTP2.«feed/3» (bin ibs) (bin cbs) (.integer mn)
      _) = .ok Lynx.Term.true
    rw [hfeed_err]
    simp [errObj, Lynx.Term.getMapKeys]

theorem http2_feed_fragmentation_invariance (initial max_size a b : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«http2_feed_fragmentation_invariance:requires/4»
        initial max_size a b = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«http2_feed_fragmentation_invariance:ensures/4»
        initial max_size a b = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«http2_feed_fragmentation_invariance:requires/4»] at requires
  rcases requires with ⟨⟨⟨⟨hinit_bin, ha_bin⟩, hb_bin⟩, hmax_int⟩, hmax0⟩
  cases initial <;> simp [Erlang.erlang.«is_binary/1»] at hinit_bin
  rename_i ibytes itrail ivalid
  have hit0 : itrail = 0 := by
    rcases itrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hinit_bin
  subst hit0
  cases a <;> simp [Erlang.erlang.«is_binary/1»] at ha_bin
  rename_i abytes atrail avalid
  have hat0 : atrail = 0 := by
    rcases atrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at ha_bin
  subst hat0
  cases b <;> simp [Erlang.erlang.«is_binary/1»] at hb_bin
  rename_i bbytes btrail bvalid
  have hbt0 : btrail = 0 := by
    rcases btrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hb_bin
  subst hbt0
  cases max_size <;> simp [Erlang.erlang.«is_integer/1»] at hmax_int
  rename_i m
  simp at hmax0
  obtain ⟨mn, rfl⟩ := Int.eq_ofNat_of_zero_le hmax0
  rcases ibytes with ⟨⟨ibs⟩⟩
  rcases abytes with ⟨⟨abs⟩⟩
  rcases bbytes with ⟨⟨bbs⟩⟩
  have hcat_ab :
      (Except.bind (binarySegment (bin abs) (.atom "all") 8)
        (fun s => Except.bind (binarySegment (bin bbs) (.atom "all") 8)
          (fun t => append s t))) = .ok (bin (abs ++ bbs)) := by
    simp only [bin, binarySegment_aligned, Except.bind, append_bytes]
  have hfeed_comb := feed_eq_drain ibs (abs ++ bbs) mn
  have hfeed_a := feed_eq_drain ibs abs mn
  have hassoc : ibs ++ (abs ++ bbs) = (ibs ++ abs) ++ bbs := (List.append_assoc ibs abs bbs).symm
  rw [hassoc] at hfeed_comb
  rcases drain_frag mn bbs (ibs ++ abs).length (ibs ++ abs) rfl [] with
    ⟨fs1, fs2, r1, r2, ha, hb, hab⟩ | ⟨fs1, fs2, r1, detail, ha, hb, hab⟩ | ⟨fs1, detail, ha, hab⟩
  · have ha' : Elixir.Cordial.Wire.HTTP2.«drain/3» (bin (ibs ++ abs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", Lynx.Term.list fs1, bin r1]) := by simpa using ha
    have hb' : Elixir.Cordial.Wire.HTTP2.«drain/3» (bin (r1 ++ bbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", Lynx.Term.list fs2, bin r2]) := by simpa using hb
    have hab' : Elixir.Cordial.Wire.HTTP2.«drain/3» (bin ((ibs ++ abs) ++ bbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", Lynx.Term.list (fs2 ++ fs1), bin r2]) := by simpa using hab
    have hf_comb :
        Elixir.Cordial.Wire.HTTP2.«feed/3» (bin ibs) (bin (abs ++ bbs)) (.integer mn) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list (fs2 ++ fs1).reverse, bin r2]) := by
      rw [hfeed_comb, hab']; simp [reverse1_list]
    have hf_a :
        Elixir.Cordial.Wire.HTTP2.«feed/3» (bin ibs) (bin abs) (.integer mn) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list fs1.reverse, bin r1]) := by
      rw [hfeed_a, ha']; simp [reverse1_list]
    have hf_b :
        Elixir.Cordial.Wire.HTTP2.«feed/3» (bin r1) (bin bbs) (.integer mn) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list fs2.reverse, bin r2]) := by
      rw [feed_eq_drain r1 bbs mn, hb']; simp [reverse1_list]
    simp only [Elixir.Cordial.HTTP2XPCLawsTest.«http2_feed_fragmentation_invariance:ensures/4»]
    change (do
      let _4 ← Except.bind (binarySegment (bin abs) (.atom "all") 8)
        (fun s => Except.bind (binarySegment (bin bbs) (.atom "all") 8)
          (fun t => append s t))
      let comb ← Elixir.Cordial.Wire.HTTP2.«feed/3» (bin ibs) _4 (.integer mn)
      let chunked ← (do
        let r ← Elixir.Cordial.Wire.HTTP2.«feed/3» (bin ibs) (bin abs) (.integer mn)
        match r with
        | Lynx.Term.tuple ⟨[.atom "ok", f1, r1']⟩ => do
          let r2' ← Elixir.Cordial.Wire.HTTP2.«feed/3» r1' (bin bbs) (.integer mn)
          match r2' with
          | Lynx.Term.tuple ⟨[.atom "ok", f2, r2'']⟩ => do
            let f12 ← Erlang.erlang.«++/2» f1 f2
            pure (Lynx.Term.tuple #[.atom "ok", f12, r2''])
          | Lynx.Term.tuple ⟨[.atom "error", f2, err]⟩ => do
            let f12 ← Erlang.erlang.«++/2» f1 f2
            pure (Lynx.Term.tuple #[.atom "error", f12, err])
          | x => Except.error (.error (.tuple #[.atom "case_clause", x]))
        | err@(Lynx.Term.tuple ⟨[.atom "error", _, _]⟩) => pure err
        | x => Except.error (.error (.tuple #[.atom "case_clause", x])))
      Erlang.erlang.«=:=/2» comb chunked) = .ok Lynx.Term.true
    rw [hcat_ab]
    simp only [bind, Except.bind, pure, Except.pure, hf_comb, hf_a, hf_b,
      Erlang.erlang.«++/2_lists», List.reverse_append, Erlang.erlang.«=:=/2_self»]
  · have ha' : Elixir.Cordial.Wire.HTTP2.«drain/3» (bin (ibs ++ abs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", Lynx.Term.list fs1, bin r1]) := by simpa using ha
    have hb' : Elixir.Cordial.Wire.HTTP2.«drain/3» (bin (r1 ++ bbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list fs2, errObj detail]) := by simpa using hb
    have hab' : Elixir.Cordial.Wire.HTTP2.«drain/3» (bin ((ibs ++ abs) ++ bbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list (fs2 ++ fs1), errObj detail]) := by simpa using hab
    have hf_comb :
        Elixir.Cordial.Wire.HTTP2.«feed/3» (bin ibs) (bin (abs ++ bbs)) (.integer mn) =
          .ok (.tuple #[.atom "error", Lynx.Term.list (fs2 ++ fs1).reverse, errObj detail]) := by
      rw [hfeed_comb, hab']; simp [reverse1_list]
    have hf_a :
        Elixir.Cordial.Wire.HTTP2.«feed/3» (bin ibs) (bin abs) (.integer mn) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list fs1.reverse, bin r1]) := by
      rw [hfeed_a, ha']; simp [reverse1_list]
    have hf_b :
        Elixir.Cordial.Wire.HTTP2.«feed/3» (bin r1) (bin bbs) (.integer mn) =
          .ok (.tuple #[.atom "error", Lynx.Term.list fs2.reverse, errObj detail]) := by
      rw [feed_eq_drain r1 bbs mn, hb']; simp [reverse1_list]
    simp only [Elixir.Cordial.HTTP2XPCLawsTest.«http2_feed_fragmentation_invariance:ensures/4»]
    change (do
      let _4 ← Except.bind (binarySegment (bin abs) (.atom "all") 8)
        (fun s => Except.bind (binarySegment (bin bbs) (.atom "all") 8)
          (fun t => append s t))
      let comb ← Elixir.Cordial.Wire.HTTP2.«feed/3» (bin ibs) _4 (.integer mn)
      let chunked ← (do
        let r ← Elixir.Cordial.Wire.HTTP2.«feed/3» (bin ibs) (bin abs) (.integer mn)
        match r with
        | Lynx.Term.tuple ⟨[.atom "ok", f1, r1']⟩ => do
          let r2' ← Elixir.Cordial.Wire.HTTP2.«feed/3» r1' (bin bbs) (.integer mn)
          match r2' with
          | Lynx.Term.tuple ⟨[.atom "ok", f2, r2'']⟩ => do
            let f12 ← Erlang.erlang.«++/2» f1 f2
            pure (Lynx.Term.tuple #[.atom "ok", f12, r2''])
          | Lynx.Term.tuple ⟨[.atom "error", f2, err]⟩ => do
            let f12 ← Erlang.erlang.«++/2» f1 f2
            pure (Lynx.Term.tuple #[.atom "error", f12, err])
          | x => Except.error (.error (.tuple #[.atom "case_clause", x]))
        | err@(Lynx.Term.tuple ⟨[.atom "error", _, _]⟩) => pure err
        | x => Except.error (.error (.tuple #[.atom "case_clause", x])))
      Erlang.erlang.«=:=/2» comb chunked) = .ok Lynx.Term.true
    rw [hcat_ab]
    simp only [bind, Except.bind, pure, Except.pure, hf_comb, hf_a, hf_b,
      Erlang.erlang.«++/2_lists», List.reverse_append, Erlang.erlang.«=:=/2_self»]
  · have ha' : Elixir.Cordial.Wire.HTTP2.«drain/3» (bin (ibs ++ abs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list fs1, errObj detail]) := by simpa using ha
    have hab' : Elixir.Cordial.Wire.HTTP2.«drain/3» (bin ((ibs ++ abs) ++ bbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list fs1, errObj detail]) := by simpa using hab
    have hf_comb :
        Elixir.Cordial.Wire.HTTP2.«feed/3» (bin ibs) (bin (abs ++ bbs)) (.integer mn) =
          .ok (.tuple #[.atom "error", Lynx.Term.list fs1.reverse, errObj detail]) := by
      rw [hfeed_comb, hab']; simp [reverse1_list]
    have hf_a :
        Elixir.Cordial.Wire.HTTP2.«feed/3» (bin ibs) (bin abs) (.integer mn) =
          .ok (.tuple #[.atom "error", Lynx.Term.list fs1.reverse, errObj detail]) := by
      rw [hfeed_a, ha']; simp [reverse1_list]
    simp only [Elixir.Cordial.HTTP2XPCLawsTest.«http2_feed_fragmentation_invariance:ensures/4»]
    change (do
      let _4 ← Except.bind (binarySegment (bin abs) (.atom "all") 8)
        (fun s => Except.bind (binarySegment (bin bbs) (.atom "all") 8)
          (fun t => append s t))
      let comb ← Elixir.Cordial.Wire.HTTP2.«feed/3» (bin ibs) _4 (.integer mn)
      let chunked ← (do
        let r ← Elixir.Cordial.Wire.HTTP2.«feed/3» (bin ibs) (bin abs) (.integer mn)
        match r with
        | Lynx.Term.tuple ⟨[.atom "ok", f1, r1']⟩ => do
          let r2' ← Elixir.Cordial.Wire.HTTP2.«feed/3» r1' (bin bbs) (.integer mn)
          match r2' with
          | Lynx.Term.tuple ⟨[.atom "ok", f2, r2'']⟩ => do
            let f12 ← Erlang.erlang.«++/2» f1 f2
            pure (Lynx.Term.tuple #[.atom "ok", f12, r2''])
          | Lynx.Term.tuple ⟨[.atom "error", f2, err]⟩ => do
            let f12 ← Erlang.erlang.«++/2» f1 f2
            pure (Lynx.Term.tuple #[.atom "error", f12, err])
          | x => Except.error (.error (.tuple #[.atom "case_clause", x]))
        | err@(Lynx.Term.tuple ⟨[.atom "error", _, _]⟩) => pure err
        | x => Except.error (.error (.tuple #[.atom "case_clause", x])))
      Erlang.erlang.«=:=/2» comb chunked) = .ok Lynx.Term.true
    rw [hcat_ab]
    simp only [bind, Except.bind, pure, Except.pure, hf_comb, hf_a,
      Erlang.erlang.«=:=/2_self»]

end HTTP2FeedProofs
