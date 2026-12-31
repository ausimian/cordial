module

public import Lynx
public import Erlang.lists
public import Elixir.Cordial.Wire.Buffer
public import Elixir.Cordial.WireLawsTest

@[expose] public section

namespace BufferProofs

private def bin (bs : List UInt8) : Lynx.Term :=
  .bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)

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
    Lynx.Term.Bitstring.matchTail (bin bs) (.atom "all") 8 = Bool.true := by
  simp only [bin, Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.bitSize]
  by_cases h : (ByteArray.mk bs.toArray).size = 0 <;> simp [h]

private theorem matchInteger_byte_bin (b : UInt8) (bs : List UInt8) :
    Lynx.Term.Bitstring.matchInteger (bin (b :: bs)) (.integer 8) 1 Bool.false Bool.false =
      some (.integer b.toNat, bin bs) :=
  Lynx.Term.Bitstring.matchInteger_byte b bs (Lynx.Term.Bitstring.valid_aligned _)

private theorem matchBinary_prefix (bs : List UInt8) (n : Nat) (hle : n ≤ bs.length) :
    Lynx.Term.Bitstring.matchBinary (bin bs) (.integer n) 8 =
      some (bin (bs.take n), bin (bs.drop n)) := by
  have hsz : (ByteArray.mk bs.toArray).size = bs.length := by simp [ByteArray.size]
  have hbits : n * 8 ≤ Lynx.Term.Bitstring.bitSize ⟨bs.toArray⟩ 0 := by
    simp only [Lynx.Term.Bitstring.bitSize, hsz]
    by_cases h0 : bs.length = 0
    · omega
    · simp [h0]; omega
  simp [bin, Lynx.Term.Bitstring.matchBinary, hbits, show n * 8 / 8 = n by omega]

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

private theorem is_list_termList (xs : List Lynx.Term) :
    Erlang.erlang.«is_list/1» (Lynx.Term.list xs) = .ok Lynx.Term.true := by
  cases xs <;> rfl

private theorem list_drop_eq_cons {bs : List UInt8} {k : Nat} (hk : k < bs.length) :
    bs.drop k = bs[k]'hk :: bs.drop (k + 1) := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons b rest ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih (by simp at hk; omega)

/-! ## `NullFrame.take_raw` specification -/

private theorem find_null_spec (bs : List UInt8) (idx max : Nat) :
    (∃ k : Nat, ∃ hk : k < bs.length,
      bs[k]'hk = (0 : UInt8) ∧
      Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin bs) (.integer idx) (.integer max) =
        .ok (.tuple #[.atom "found", .integer (idx + k)]) ∧
      ∀ tail : List UInt8,
        Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin (bs ++ tail)) (.integer idx) (.integer max) =
          .ok (.tuple #[.atom "found", .integer (idx + k)])) ∨
    Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin bs) (.integer idx) (.integer max) =
      .ok (.atom "more") ∨
    (Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin bs) (.integer idx) (.integer max) =
        .ok (.atom "too_large") ∧
      ∀ tail : List UInt8,
        Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin (bs ++ tail)) (.integer idx) (.integer max) =
          .ok (.atom "too_large")) := by
  induction bs generalizing idx with
  | nil =>
    right; left
    unfold Elixir.Cordial.Wire.NullFrame.«find_null/3»
    simp [bin, Lynx.Term.Bitstring.matchInteger_byte_nil, Lynx.Term.Bitstring.matchEnd_byte_nil,
      Lynx.Term.Bitstring.extract]
  | cons b rest ih =>
    cases hb : b.toNat with
    | zero =>
      left
      have hb0 : b = (0 : UInt8) := by
        apply UInt8.toBitVec_inj.mp
        apply BitVec.eq_of_toNat_eq
        exact hb
      refine ⟨0, by simp, by simp [hb0], ?_, ?_⟩
      · unfold Elixir.Cordial.Wire.NullFrame.«find_null/3»
        have hmi := matchInteger_byte_bin b rest
        have hmt := matchTail_aligned rest
        simp only [hmi, hb, Lynx.Term.Bitstring.extract, hmt]
        rfl
      · intro tail
        unfold Elixir.Cordial.Wire.NullFrame.«find_null/3»
        have hmi := matchInteger_byte_bin b (rest ++ tail)
        have hmt := matchTail_aligned (rest ++ tail)
        simp only [List.cons_append, hmi, hb, Lynx.Term.Bitstring.extract, hmt]
        rfl
    | succ m =>
      have hstep_bs :
          Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin (b :: rest)) (.integer idx) (.integer max) =
          Lynx.Except.guard (Erlang.erlang.«</2» (.integer idx) (.integer max))
            (fun _ => do
              let _3 ← Erlang.erlang.«+/2» (.integer idx) (.integer 1)
              Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin rest) _3 (.integer max))
            (fun _ => pure (.atom "too_large")) := by
        have hmi := matchInteger_byte_bin b rest
        have hmt := matchTail_aligned rest
        conv => lhs; unfold Elixir.Cordial.Wire.NullFrame.«find_null/3»
        simp only [hmi, hb, Lynx.Term.Bitstring.extract, hmt]
      have hstep_app : ∀ tail : List UInt8,
          Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin ((b :: rest) ++ tail)) (.integer idx) (.integer max) =
          Lynx.Except.guard (Erlang.erlang.«</2» (.integer idx) (.integer max))
            (fun _ => do
              let _3 ← Erlang.erlang.«+/2» (.integer idx) (.integer 1)
              Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin (rest ++ tail)) _3 (.integer max))
            (fun _ => pure (.atom "too_large")) := by
        intro tail
        have hmi := matchInteger_byte_bin b (rest ++ tail)
        have hmt := matchTail_aligned (rest ++ tail)
        conv => lhs; rw [List.cons_append]; unfold Elixir.Cordial.Wire.NullFrame.«find_null/3»
        simp only [hmi, hb, Lynx.Term.Bitstring.extract, hmt]
      by_cases hlt : idx < max
      · have hlt_eval : Erlang.erlang.«</2» (.integer idx) (.integer max) = .ok Lynx.Term.true := by
          simp [show (idx : Int) < (max : Int) by omega]
        have hidx : ((idx : Int) + 1) = ((idx + 1 : Nat) : Int) := by omega
        have hrec_bs :
            Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin (b :: rest)) (.integer idx) (.integer max) =
            Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin rest) (.integer ((idx + 1 : Nat) : Int)) (.integer max) := by
          rw [hstep_bs]
          simp only [hlt_eval, Erlang.erlang.«+/2», Lynx.Except.guard, Lynx.Except.tryWith,
            Lynx.Term.true, bind, Except.bind, hidx]
        have hrec_app : ∀ tail : List UInt8,
            Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin ((b :: rest) ++ tail)) (.integer idx) (.integer max) =
            Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin (rest ++ tail)) (.integer ((idx + 1 : Nat) : Int)) (.integer max) := by
          intro tail
          rw [hstep_app tail]
          simp only [hlt_eval, Erlang.erlang.«+/2», Lynx.Except.guard, Lynx.Except.tryWith,
            Lynx.Term.true, bind, Except.bind, hidx]
        rcases ih (idx + 1) with ⟨k, hk, hzero, hfound, hfound_app⟩ | hmore | ⟨htoo, htoo_app⟩
        · left
          have hsum : ((idx + 1 : Nat) : Int) + (k : Int) = (idx : Int) + ((k + 1 : Nat) : Int) := by omega
          refine ⟨k + 1, by simp; omega, by simp [hzero], ?_, ?_⟩
          · rw [hrec_bs, hfound, hsum]
          · intro tail
            rw [hrec_app tail, hfound_app tail, hsum]
        · right; left
          rw [hrec_bs, hmore]
        · right; right
          exact ⟨by rw [hrec_bs, htoo], fun tail => by rw [hrec_app tail, htoo_app tail]⟩
      · have hge_eval : Erlang.erlang.«</2» (.integer idx) (.integer max) = .ok Lynx.Term.false := by
          simp [show ¬ ((idx : Int) < (max : Int)) by omega]
        right; right
        constructor
        · rw [hstep_bs]
          simp only [hge_eval, Lynx.Except.guard, Lynx.Except.tryWith, Lynx.Term.false]
          rfl
        · intro tail
          rw [hstep_app tail]
          simp only [hge_eval, Lynx.Except.guard, Lynx.Except.tryWith, Lynx.Term.false]
          rfl

private theorem null_take_spec (bs : List UInt8) (max : Nat) :
    (∃ (frame : Lynx.Term) (rest : List UInt8),
      rest.length < bs.length ∧
      Elixir.Cordial.Wire.NullFrame.«take_raw/2» (bin bs) (.integer max) =
        .ok (.tuple #[.atom "ok", frame, bin rest]) ∧
      ∀ tail : List UInt8,
        Elixir.Cordial.Wire.NullFrame.«take_raw/2» (bin (bs ++ tail)) (.integer max) =
          .ok (.tuple #[.atom "ok", frame, bin (rest ++ tail)])) ∨
    Elixir.Cordial.Wire.NullFrame.«take_raw/2» (bin bs) (.integer max) =
      .ok (.tuple #[.atom "more", bin bs]) ∨
    (∃ detail : Lynx.Term,
      Elixir.Cordial.Wire.NullFrame.«take_raw/2» (bin bs) (.integer max) = .ok (errTerm detail) ∧
      ∀ tail : List UInt8,
        Elixir.Cordial.Wire.NullFrame.«take_raw/2» (bin (bs ++ tail)) (.integer max) =
          .ok (errTerm detail)) := by
  have hfind := find_null_spec bs 0 max
  rcases hfind with ⟨k, hk, hzero, hfound, hfound_app⟩ | hmore | ⟨htoo, htoo_app⟩
  · left
    have hfound0 :
        Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin bs) (.integer 0) (.integer max) =
          .ok (.tuple #[.atom "found", .integer k]) := by
      simpa using hfound
    have hdrop : bs.drop k = (0 : UInt8) :: bs.drop (k + 1) := by
      rw [list_drop_eq_cons hk, hzero]
    have hmb := matchBinary_prefix bs k (by omega)
    rw [hdrop] at hmb
    have hmi0 := matchInteger_byte_bin (0 : UInt8) (bs.drop (k + 1))
    have hmt := matchTail_aligned (bs.drop (k + 1))
    refine ⟨bin (bs.take k), bs.drop (k + 1), by simp; omega, ?_, ?_⟩
    · simp [Elixir.Cordial.Wire.NullFrame.«take_raw/2»,
        hfound0, hmb, hmi0, hmt, Lynx.Term.Bitstring.extract]
    · intro tail
      have hfound_t :
          Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin (bs ++ tail)) (.integer 0) (.integer max) =
            .ok (.tuple #[.atom "found", .integer k]) := by
        simpa using hfound_app tail
      have htake_t : (bs ++ tail).take k = bs.take k := List.take_append_of_le_length (by omega)
      have hdrop_t : (bs ++ tail).drop k = (0 : UInt8) :: (bs.drop (k + 1) ++ tail) := by
        rw [List.drop_append_of_le_length (by omega), hdrop, List.cons_append]
      have hmb_t := matchBinary_prefix (bs ++ tail) k (by simp; omega)
      rw [htake_t, hdrop_t] at hmb_t
      have hmi_t := matchInteger_byte_bin (0 : UInt8) (bs.drop (k + 1) ++ tail)
      have hmt_t := matchTail_aligned (bs.drop (k + 1) ++ tail)
      simp [Elixir.Cordial.Wire.NullFrame.«take_raw/2»,
        hfound_t, hmb_t, hmi_t, hmt_t, Lynx.Term.Bitstring.extract]
  · right; left
    have hmore0 :
        Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin bs) (.integer 0) (.integer max) =
          .ok (.atom "more") := hmore
    simp [Elixir.Cordial.Wire.NullFrame.«take_raw/2», hmore0]
  · right; right
    refine ⟨.atom "frame_too_large", ?_, ?_⟩
    · have htoo0 :
          Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin bs) (.integer 0) (.integer max) =
            .ok (.atom "too_large") := htoo
      simp [Elixir.Cordial.Wire.NullFrame.«take_raw/2», Elixir.Cordial.Error.«new/2»,
        errTerm, htoo0]
    · intro tail
      have htoo_t :
          Elixir.Cordial.Wire.NullFrame.«find_null/3» (bin (bs ++ tail)) (.integer 0) (.integer max) =
            .ok (.atom "too_large") := htoo_app tail
      simp [Elixir.Cordial.Wire.NullFrame.«take_raw/2», Elixir.Cordial.Error.«new/2»,
        errTerm, htoo_t]

/-! ## `LengthFrame.take_raw` specification -/

private theorem length_take_spec (bs : List UInt8) (max : Nat) :
    (∃ (frame : Lynx.Term) (rest : List UInt8),
      rest.length < bs.length ∧
      Elixir.Cordial.Wire.LengthFrame.«take_raw/2» (bin bs) (.integer max) =
        .ok (.tuple #[.atom "ok", frame, bin rest]) ∧
      ∀ tail : List UInt8,
        Elixir.Cordial.Wire.LengthFrame.«take_raw/2» (bin (bs ++ tail)) (.integer max) =
          .ok (.tuple #[.atom "ok", frame, bin (rest ++ tail)])) ∨
    Elixir.Cordial.Wire.LengthFrame.«take_raw/2» (bin bs) (.integer max) =
      .ok (.tuple #[.atom "more", bin bs]) ∨
    (∃ detail : Lynx.Term,
      Elixir.Cordial.Wire.LengthFrame.«take_raw/2» (bin bs) (.integer max) = .ok (errTerm detail) ∧
      ∀ tail : List UInt8,
        Elixir.Cordial.Wire.LengthFrame.«take_raw/2» (bin (bs ++ tail)) (.integer max) =
          .ok (errTerm detail)) := by
  by_cases hlt4 : bs.length < 4
  · right; left
    have hlt4' : (bs.length : Int) < 4 := by omega
    simp [Elixir.Cordial.Wire.LengthFrame.«take_raw/2», hlt4']
  · let head := bs.take 4
    let r := bs.drop 4
    have hhead_len : head.length = 4 := by simp [head]; omega
    have hsplit : head ++ r = bs := List.take_append_drop 4 bs
    have hr_len : r.length + 4 = bs.length := by
      have := congrArg List.length hsplit
      rw [List.length_append, hhead_len] at this; omega
    let sz : Nat := head.foldl (fun value b => value * 256 + b.toNat) 0
    have hmi :
        Lynx.Term.Bitstring.matchInteger (bin bs) (.integer 32) 1 Bool.false Bool.false =
          some (.integer sz, bin r) := by
      have h := Lynx.Term.Bitstring.matchInteger_bytes head r (Lynx.Term.Bitstring.valid_aligned _)
        32 (by omega)
      simpa only [bin, hsplit] using h
    have hmi_app : ∀ tail : List UInt8,
        Lynx.Term.Bitstring.matchInteger (bin (bs ++ tail)) (.integer 32) 1 Bool.false Bool.false =
          some (.integer sz, bin (r ++ tail)) := by
      intro tail
      have h := Lynx.Term.Bitstring.matchInteger_bytes head (r ++ tail)
        (Lynx.Term.Bitstring.valid_aligned _) 32 (by omega)
      have hcat : head ++ (r ++ tail) = bs ++ tail := by rw [← List.append_assoc, hsplit]
      simpa only [bin, hcat] using h
    have hmt_r := matchTail_aligned r
    have hnot4 : ¬ (bs.length : Int) < 4 := by omega
    have hnot4_app : ∀ tail : List UInt8, ¬ ((bs.length : Int) + (tail.length : Int)) < 4 := by
      intro tail; omega
    by_cases hbig : max < sz
    · right; right
      have hbig' : (max : Int) < (sz : Int) := by omega
      refine ⟨.atom "frame_too_large", ?_, ?_⟩
      · simp [Elixir.Cordial.Wire.LengthFrame.«take_raw/2», Elixir.Cordial.Error.«new/2»,
          errTerm, hnot4, hmi, hmt_r, Lynx.Term.Bitstring.extract, hbig']
      · intro tail
        have hmt_rt := matchTail_aligned (r ++ tail)
        simp [Elixir.Cordial.Wire.LengthFrame.«take_raw/2», Elixir.Cordial.Error.«new/2»,
          errTerm, hnot4_app tail, hmi_app tail, hmt_rt, Lynx.Term.Bitstring.extract, hbig']
    · have hnot_big : ¬ (max : Int) < (sz : Int) := by omega
      by_cases hshort : r.length < sz
      · right; left
        have hshort' : (r.length : Int) < (sz : Int) := by omega
        simp [Elixir.Cordial.Wire.LengthFrame.«take_raw/2»,
          hnot4, hmi, hmt_r, Lynx.Term.Bitstring.extract, hnot_big, hshort']
      · left
        have hle_r : sz ≤ r.length := by omega
        have hnot_short : ¬ (r.length : Int) < (sz : Int) := by omega
        have hmb := matchBinary_prefix r sz hle_r
        have hmt_rem := matchTail_aligned (r.drop sz)
        refine ⟨bin (r.take sz), r.drop sz, by simp; omega, ?_, ?_⟩
        · simp [Elixir.Cordial.Wire.LengthFrame.«take_raw/2»,
            hnot4, hmi, hmt_r, Lynx.Term.Bitstring.extract, hnot_big, hnot_short, hmb, hmt_rem]
        · intro tail
          have hnot_short_t : ¬ ((r.length : Int) + (tail.length : Int)) < (sz : Int) := by omega
          have hmb_t := matchBinary_prefix (r ++ tail) sz (by simp; omega)
          have htake_t : (r ++ tail).take sz = r.take sz := List.take_append_of_le_length hle_r
          have hdrop_t : (r ++ tail).drop sz = r.drop sz ++ tail := List.drop_append_of_le_length hle_r
          rw [htake_t, hdrop_t] at hmb_t
          have hmt_rt := matchTail_aligned (r ++ tail)
          have hmt_rem_t := matchTail_aligned (r.drop sz ++ tail)
          simp [Elixir.Cordial.Wire.LengthFrame.«take_raw/2»,
            hnot4_app tail, hmi_app tail, hmt_rt, Lynx.Term.Bitstring.extract,
            hnot_big, hnot_short_t, hmb_t, hmt_rem_t]

/-! ## `MuxFrame.take_raw` specification -/

private theorem mux_take_spec (bs : List UInt8) (max : Nat) :
    (∃ (frame : Lynx.Term) (rest : List UInt8),
      rest.length < bs.length ∧
      Elixir.Cordial.Wire.MuxFrame.«take_raw/2» (bin bs) (.integer max) =
        .ok (.tuple #[.atom "ok", frame, bin rest]) ∧
      ∀ tail : List UInt8,
        Elixir.Cordial.Wire.MuxFrame.«take_raw/2» (bin (bs ++ tail)) (.integer max) =
          .ok (.tuple #[.atom "ok", frame, bin (rest ++ tail)])) ∨
    Elixir.Cordial.Wire.MuxFrame.«take_raw/2» (bin bs) (.integer max) =
      .ok (.tuple #[.atom "more", bin bs]) ∨
    (∃ detail : Lynx.Term,
      Elixir.Cordial.Wire.MuxFrame.«take_raw/2» (bin bs) (.integer max) = .ok (errTerm detail) ∧
      ∀ tail : List UInt8,
        Elixir.Cordial.Wire.MuxFrame.«take_raw/2» (bin (bs ++ tail)) (.integer max) =
          .ok (errTerm detail)) := by
  by_cases hmax16 : max < 16
  · right; right
    have hnot16 : ¬ (16 : Int) ≤ (max : Int) := by omega
    refine ⟨.atom "invalid_input", ?_, ?_⟩
    · simp [Elixir.Cordial.Wire.MuxFrame.«take_raw/2», Elixir.Cordial.Error.«new/2»,
        errTerm, hnot16]
    · intro tail
      simp [Elixir.Cordial.Wire.MuxFrame.«take_raw/2», Elixir.Cordial.Error.«new/2»,
        errTerm, hnot16]
  · have hge16 : (16 : Int) ≤ (max : Int) := by omega
    by_cases hlt16 : bs.length < 16
    · right; left
      have hlt16' : (bs.length : Int) < 16 := by omega
      simp [Elixir.Cordial.Wire.MuxFrame.«take_raw/2», hge16, hlt16']
    · let h0 := bs.take 4
      let s1 := bs.drop 4
      let h1 := s1.take 4
      let s2 := s1.drop 4
      let h2 := s2.take 4
      let s3 := s2.drop 4
      let h3 := s3.take 4
      let r := s3.drop 4
      have hh0_len : h0.length = 4 := by simp [h0]; omega
      have hs1_len : s1.length + 4 = bs.length := by simp [s1]; omega
      have hh1_len : h1.length = 4 := by simp [h1]; omega
      have hs2_len : s2.length + 4 = s1.length := by simp [s2]; omega
      have hh2_len : h2.length = 4 := by simp [h2]; omega
      have hs3_len : s3.length + 4 = s2.length := by simp [s3]; omega
      have hh3_len : h3.length = 4 := by simp [h3]; omega
      have hr_len : r.length + 16 = bs.length := by simp [r, s3, s2, s1]; omega
      have eq0 : h0 ++ s1 = bs := List.take_append_drop 4 bs
      have eq1 : h1 ++ s2 = s1 := List.take_append_drop 4 s1
      have eq2 : h2 ++ s3 = s2 := List.take_append_drop 4 s2
      have eq3 : h3 ++ r = s3 := List.take_append_drop 4 s3
      let sz : Nat := h0.foldr (fun byte value => byte.toNat + 256 * value) 0
      let ver : Nat := h1.foldr (fun byte value => byte.toNat + 256 * value) 0
      let msg : Nat := h2.foldr (fun byte value => byte.toNat + 256 * value) 0
      let tag : Nat := h3.foldr (fun byte value => byte.toNat + 256 * value) 0
      have hmi0 : Lynx.Term.Bitstring.matchInteger (bin bs) (.integer 32) 1 Bool.false Bool.true =
          some (.integer sz, bin s1) := by
        have h := Lynx.Term.Bitstring.matchInteger_little_bytes h0 s1
          (Lynx.Term.Bitstring.valid_aligned _) 32 (by omega)
        simpa only [bin, eq0] using h
      have hmi1 : Lynx.Term.Bitstring.matchInteger (bin s1) (.integer 32) 1 Bool.false Bool.true =
          some (.integer ver, bin s2) := by
        have h := Lynx.Term.Bitstring.matchInteger_little_bytes h1 s2
          (Lynx.Term.Bitstring.valid_aligned _) 32 (by omega)
        simpa only [bin, eq1] using h
      have hmi2 : Lynx.Term.Bitstring.matchInteger (bin s2) (.integer 32) 1 Bool.false Bool.true =
          some (.integer msg, bin s3) := by
        have h := Lynx.Term.Bitstring.matchInteger_little_bytes h2 s3
          (Lynx.Term.Bitstring.valid_aligned _) 32 (by omega)
        simpa only [bin, eq2] using h
      have hmi3 : Lynx.Term.Bitstring.matchInteger (bin s3) (.integer 32) 1 Bool.false Bool.true =
          some (.integer tag, bin r) := by
        have h := Lynx.Term.Bitstring.matchInteger_little_bytes h3 r
          (Lynx.Term.Bitstring.valid_aligned _) 32 (by omega)
        simpa only [bin, eq3] using h
      have hmi0_app : ∀ tail : List UInt8,
          Lynx.Term.Bitstring.matchInteger (bin (bs ++ tail)) (.integer 32) 1 Bool.false Bool.true =
            some (.integer sz, bin (s1 ++ tail)) := by
        intro tail
        have h := Lynx.Term.Bitstring.matchInteger_little_bytes h0 (s1 ++ tail)
          (Lynx.Term.Bitstring.valid_aligned _) 32 (by omega)
        have hcat : h0 ++ (s1 ++ tail) = bs ++ tail := by rw [← List.append_assoc, eq0]
        simpa only [bin, hcat] using h
      have hmi1_app : ∀ tail : List UInt8,
          Lynx.Term.Bitstring.matchInteger (bin (s1 ++ tail)) (.integer 32) 1 Bool.false Bool.true =
            some (.integer ver, bin (s2 ++ tail)) := by
        intro tail
        have h := Lynx.Term.Bitstring.matchInteger_little_bytes h1 (s2 ++ tail)
          (Lynx.Term.Bitstring.valid_aligned _) 32 (by omega)
        have hcat : h1 ++ (s2 ++ tail) = s1 ++ tail := by rw [← List.append_assoc, eq1]
        simpa only [bin, hcat] using h
      have hmi2_app : ∀ tail : List UInt8,
          Lynx.Term.Bitstring.matchInteger (bin (s2 ++ tail)) (.integer 32) 1 Bool.false Bool.true =
            some (.integer msg, bin (s3 ++ tail)) := by
        intro tail
        have h := Lynx.Term.Bitstring.matchInteger_little_bytes h2 (s3 ++ tail)
          (Lynx.Term.Bitstring.valid_aligned _) 32 (by omega)
        have hcat : h2 ++ (s3 ++ tail) = s2 ++ tail := by rw [← List.append_assoc, eq2]
        simpa only [bin, hcat] using h
      have hmi3_app : ∀ tail : List UInt8,
          Lynx.Term.Bitstring.matchInteger (bin (s3 ++ tail)) (.integer 32) 1 Bool.false Bool.true =
            some (.integer tag, bin (r ++ tail)) := by
        intro tail
        have h := Lynx.Term.Bitstring.matchInteger_little_bytes h3 (r ++ tail)
          (Lynx.Term.Bitstring.valid_aligned _) 32 (by omega)
        have hcat : h3 ++ (r ++ tail) = s3 ++ tail := by rw [← List.append_assoc, eq3]
        simpa only [bin, hcat] using h
      have hmt_r := matchTail_aligned r
      have hnot16 : ¬ (bs.length : Int) < 16 := by omega
      have hnot16_app : ∀ tail : List UInt8, ¬ ((bs.length : Int) + (tail.length : Int)) < 16 := by
        intro tail; omega
      by_cases hsmall : sz < 16
      · right; right
        have hsmall' : (sz : Int) < 16 := by omega
        refine ⟨.atom "size_too_small", ?_, ?_⟩
        · simp [Elixir.Cordial.Wire.MuxFrame.«take_raw/2», Elixir.Cordial.Error.«new/2»,
            errTerm, hge16, hnot16, hmi0, hmi1, hmi2, hmi3,
            hmt_r, Lynx.Term.Bitstring.extract, hsmall']
        · intro tail
          have hmt_rt := matchTail_aligned (r ++ tail)
          simp [Elixir.Cordial.Wire.MuxFrame.«take_raw/2», Elixir.Cordial.Error.«new/2»,
            errTerm, hge16, hnot16_app tail,
            hmi0_app tail, hmi1_app tail, hmi2_app tail, hmi3_app tail,
            hmt_rt, Lynx.Term.Bitstring.extract, hsmall']
      · have hnot_small : ¬ (sz : Int) < 16 := by omega
        by_cases hbig : max < sz
        · right; right
          have hbig' : (max : Int) < (sz : Int) := by omega
          refine ⟨.atom "frame_too_large", ?_, ?_⟩
          · simp [Elixir.Cordial.Wire.MuxFrame.«take_raw/2», Elixir.Cordial.Error.«new/2»,
              errTerm, hge16, hnot16, hmi0, hmi1, hmi2, hmi3,
              hmt_r, Lynx.Term.Bitstring.extract, hnot_small, hbig']
          · intro tail
            have hmt_rt := matchTail_aligned (r ++ tail)
            simp [Elixir.Cordial.Wire.MuxFrame.«take_raw/2», Elixir.Cordial.Error.«new/2»,
              errTerm, hge16, hnot16_app tail,
              hmi0_app tail, hmi1_app tail, hmi2_app tail, hmi3_app tail,
              hmt_rt, Lynx.Term.Bitstring.extract, hnot_small, hbig']
        · have hnot_big : ¬ (max : Int) < (sz : Int) := by omega
          let psz : Nat := sz - 16
          have hsub : ((sz : Int) - 16) = (psz : Int) := by omega
          by_cases hshort : r.length < psz
          · right; left
            have hshort' : (r.length : Int) < (psz : Int) := by omega
            simp [Elixir.Cordial.Wire.MuxFrame.«take_raw/2»,
              hge16, hnot16, hmi0, hmi1, hmi2, hmi3,
              hmt_r, Lynx.Term.Bitstring.extract, hnot_small, hnot_big, hsub, hshort']
          · left
            have hle_r : psz ≤ r.length := by omega
            have hnot_short : ¬ (r.length : Int) < (psz : Int) := by omega
            have hmb := matchBinary_prefix r psz hle_r
            have hmt_rem := matchTail_aligned (r.drop psz)
            let frame : Lynx.Term :=
              .tuple #[.integer ver, .integer msg, .integer tag, bin (r.take psz)]
            refine ⟨frame, r.drop psz, by simp; omega, ?_, ?_⟩
            · simp [Elixir.Cordial.Wire.MuxFrame.«take_raw/2», frame,
                hge16, hnot16, hmi0, hmi1, hmi2, hmi3,
                hmt_r, Lynx.Term.Bitstring.extract, hnot_small, hnot_big, hsub,
                hnot_short, hmb, hmt_rem]
            · intro tail
              have hnot_short_t : ¬ ((r.length : Int) + (tail.length : Int)) < (psz : Int) := by omega
              have hmb_t := matchBinary_prefix (r ++ tail) psz (by simp; omega)
              have htake_t : (r ++ tail).take psz = r.take psz := List.take_append_of_le_length hle_r
              have hdrop_t : (r ++ tail).drop psz = r.drop psz ++ tail := List.drop_append_of_le_length hle_r
              rw [htake_t, hdrop_t] at hmb_t
              have hmt_rt := matchTail_aligned (r ++ tail)
              have hmt_rem_t := matchTail_aligned (r.drop psz ++ tail)
              simp [Elixir.Cordial.Wire.MuxFrame.«take_raw/2», frame,
                hge16, hnot16_app tail,
                hmi0_app tail, hmi1_app tail, hmi2_app tail, hmi3_app tail,
                hmt_rt, Lynx.Term.Bitstring.extract, hnot_small, hnot_big, hsub,
                hnot_short_t, hmb_t, hmt_rem_t]

/-! ## `AFCFrame.take_raw` specification -/

private theorem matchEnd_empty :
    Lynx.Term.Bitstring.matchEnd (bin []) = Bool.true := by
  decide

private theorem matchTail_size (bs : List UInt8) :
    Lynx.Term.Bitstring.matchTail (bin bs) (.integer bs.length) 8 = Bool.true := by
  have hsz : (ByteArray.mk bs.toArray).size = bs.length := by simp [ByteArray.size]
  simp only [bin, Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.bitSize, hsz]
  by_cases h0 : bs.length = 0 <;> simp [h0]

private theorem afc_decode_header_cases (hdr : List UInt8) (hlen : hdr.length = 40) (max : Nat)
    (hmax : 40 ≤ max) :
    (∃ (entire_len this_len pkt op : Nat),
      40 ≤ this_len ∧ this_len ≤ entire_len ∧ entire_len ≤ max ∧ ¬ (op = 2 ∧ this_len ≠ 40) ∧
      Elixir.Cordial.Wire.AFCFrame.«decode_header/2» (bin hdr) (.integer max) =
        .ok (.tuple #[.atom "ok", .map [
          (.atom "entire_length", .integer entire_len),
          (.atom "this_length", .integer this_len),
          (.atom "packet_num", .integer pkt),
          (.atom "operation", .integer op)]])) ∨
    (∃ detail : Lynx.Term,
      Elixir.Cordial.Wire.AFCFrame.«decode_header/2» (bin hdr) (.integer max) =
        .ok (errTerm detail)) := by
  let m := hdr.take 8
  let s0 := hdr.drop 8
  let b0 := s0.take 8
  let s1 := s0.drop 8
  let b1 := s1.take 8
  let s2 := s1.drop 8
  let b2 := s2.take 8
  let b3 := s2.drop 8
  have hm_len : m.length = 8 := by simp [m, hlen]
  have hs0_len : s0.length = 32 := by simp [s0, hlen]
  have hb0_len : b0.length = 8 := by simp [b0, hs0_len]
  have hs1_len : s1.length = 24 := by simp [s1, hs0_len]
  have hb1_len : b1.length = 8 := by simp [b1, hs1_len]
  have hs2_len : s2.length = 16 := by simp [s2, hs1_len]
  have hb2_len : b2.length = 8 := by simp [b2, hs2_len]
  have hb3_len : b3.length = 8 := by simp [b3, hs2_len]
  have eq0 : b0 ++ s1 = s0 := List.take_append_drop 8 s0
  have eq1 : b1 ++ s2 = s1 := List.take_append_drop 8 s1
  have eq2 : b2 ++ b3 = s2 := List.take_append_drop 8 s2
  let entire_len : Nat := b0.foldr (fun byte value => byte.toNat + 256 * value) 0
  let this_len : Nat := b1.foldr (fun byte value => byte.toNat + 256 * value) 0
  let pkt : Nat := b2.foldr (fun byte value => byte.toNat + 256 * value) 0
  let op : Nat := b3.foldr (fun byte value => byte.toNat + 256 * value) 0
  have hmb_m : Lynx.Term.Bitstring.matchBinary (bin hdr) (.integer 8) 8 =
      some (bin m, bin s0) := matchBinary_prefix hdr 8 (by omega)
  have hmi0 : Lynx.Term.Bitstring.matchInteger (bin s0) (.integer 64) 1 Bool.false Bool.true =
      some (.integer entire_len, bin s1) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes b0 s1
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by omega)
    simpa only [bin, eq0] using h
  have hmi1 : Lynx.Term.Bitstring.matchInteger (bin s1) (.integer 64) 1 Bool.false Bool.true =
      some (.integer this_len, bin s2) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes b1 s2
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by omega)
    simpa only [bin, eq1] using h
  have hmi2 : Lynx.Term.Bitstring.matchInteger (bin s2) (.integer 64) 1 Bool.false Bool.true =
      some (.integer pkt, bin b3) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes b2 b3
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by omega)
    simpa only [bin, eq2] using h
  have hmi3 : Lynx.Term.Bitstring.matchInteger (bin b3) (.integer 64) 1 Bool.false Bool.true =
      some (.integer op, bin []) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes b3 []
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by omega)
    simpa only [bin, List.append_nil] using h
  have hge40 : (40 : Int) ≤ (max : Int) := by omega
  have hstep :
      Elixir.Cordial.Wire.AFCFrame.«decode_header/2» (bin hdr) (.integer max) =
      Elixir.Cordial.Wire.AFCFrame.«validate_header/6»
        (bin m) (.integer entire_len) (.integer this_len) (.integer pkt) (.integer op) (.integer max) := by
    simp [Elixir.Cordial.Wire.AFCFrame.«decode_header/2»,
      hge40, hlen, hmb_m, hmi0, hmi1, hmi2, hmi3, matchEnd_empty, Lynx.Term.Bitstring.extract]
  rw [hstep]
  have hmagic_cases :
      Erlang.erlang.«/=/2» (bin m)
        (.bitstring ⟨#[67, 70, 65, 54, 76, 80, 65, 65]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
        .ok (.atom "true") ∨
      Erlang.erlang.«/=/2» (bin m)
        (.bitstring ⟨#[67, 70, 65, 54, 76, 80, 65, 65]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
        .ok (.atom "false") := by
    by_cases h : m = [67, 70, 65, 54, 76, 80, 65, 65]
    · right
      rw [h]
      rfl
    · left
      have hba : (ByteArray.mk m.toArray) ≠ (ByteArray.mk #[67, 70, 65, 54, 76, 80, 65, 65]) := by
        intro heq
        apply h
        have := congrArg (fun b : ByteArray => b.data.toList) heq
        simpa using this
      simp [bin, Erlang.erlang.«/=/2», Lynx.Term.binary_compare_eq, hba]
  rcases hmagic_cases with hmag_t | hmag_f
  · right
    refine ⟨.atom "invalid_magic", ?_⟩
    simp [Elixir.Cordial.Wire.AFCFrame.«validate_header/6», Elixir.Cordial.Error.«new/2»,
      errTerm, hmag_t]
  · by_cases ht : this_len < 40
    · right
      have ht' : (this_len : Int) < 40 := by omega
      refine ⟨.atom "this_length_too_small", ?_⟩
      simp [Elixir.Cordial.Wire.AFCFrame.«validate_header/6», Elixir.Cordial.Error.«new/2»,
        errTerm, hmag_f, ht']
    · by_cases he : entire_len < this_len
      · right
        have ht' : ¬ (this_len : Int) < 40 := by omega
        have he' : (entire_len : Int) < (this_len : Int) := by omega
        refine ⟨.atom "entire_length_too_small", ?_⟩
        simp [Elixir.Cordial.Wire.AFCFrame.«validate_header/6», Elixir.Cordial.Error.«new/2»,
          errTerm, hmag_f, ht', he']
      · by_cases hbig : max < entire_len
        · right
          have ht' : ¬ (this_len : Int) < 40 := by omega
          have he' : ¬ (entire_len : Int) < (this_len : Int) := by omega
          have hbig' : (max : Int) < (entire_len : Int) := by omega
          refine ⟨.atom "frame_too_large", ?_⟩
          simp [Elixir.Cordial.Wire.AFCFrame.«validate_header/6», Elixir.Cordial.Error.«new/2»,
            errTerm, hmag_f, ht', he', hbig']
        · by_cases hop2 : op = 2 ∧ this_len ≠ 40
          · right
            have ht' : ¬ (this_len : Int) < 40 := by omega
            have he' : ¬ (entire_len : Int) < (this_len : Int) := by omega
            have hbig' : ¬ (max : Int) < (entire_len : Int) := by omega
            have h2 : (op : Int) = 2 := by omega
            have hne40 : ¬ (this_len : Int) = 40 := by omega
            refine ⟨.atom "unexpected_header_payload", ?_⟩
            simp [Elixir.Cordial.Wire.AFCFrame.«validate_header/6», Elixir.Cordial.Error.«new/2»,
              errTerm, hmag_f, ht', he', hbig', h2, hne40]
          · left
            have ht' : ¬ (this_len : Int) < 40 := by omega
            have he' : ¬ (entire_len : Int) < (this_len : Int) := by omega
            have hbig' : ¬ (max : Int) < (entire_len : Int) := by omega
            refine ⟨entire_len, this_len, pkt, op, by omega, by omega, by omega, hop2, ?_⟩
            by_cases h2 : (op : Int) = 2
            · have h40 : (this_len : Int) = 40 := by omega
              have he40 : ¬ (entire_len : Int) < 40 := by omega
              simp [Elixir.Cordial.Wire.AFCFrame.«validate_header/6»,
                hmag_f, hbig', h2, h40, he40]
            · simp [Elixir.Cordial.Wire.AFCFrame.«validate_header/6»,
                hmag_f, ht', he', hbig', h2]

private theorem afc_take_spec (bs : List UInt8) (max : Nat) :
    (∃ (frame : Lynx.Term) (rest : List UInt8),
      rest.length < bs.length ∧
      Elixir.Cordial.Wire.AFCFrame.«take_raw/2» (bin bs) (.integer max) =
        .ok (.tuple #[.atom "ok", frame, bin rest]) ∧
      ∀ tail : List UInt8,
        Elixir.Cordial.Wire.AFCFrame.«take_raw/2» (bin (bs ++ tail)) (.integer max) =
          .ok (.tuple #[.atom "ok", frame, bin (rest ++ tail)])) ∨
    Elixir.Cordial.Wire.AFCFrame.«take_raw/2» (bin bs) (.integer max) =
      .ok (.tuple #[.atom "more", bin bs]) ∨
    (∃ detail : Lynx.Term,
      Elixir.Cordial.Wire.AFCFrame.«take_raw/2» (bin bs) (.integer max) = .ok (errTerm detail) ∧
      ∀ tail : List UInt8,
        Elixir.Cordial.Wire.AFCFrame.«take_raw/2» (bin (bs ++ tail)) (.integer max) =
          .ok (errTerm detail)) := by
  by_cases hmax40 : max < 40
  · right; right
    have hnot40 : ¬ (40 : Int) ≤ (max : Int) := by omega
    refine ⟨.atom "invalid_input", ?_, ?_⟩
    · simp [Elixir.Cordial.Wire.AFCFrame.«take_raw/2», Elixir.Cordial.Error.«new/2»,
        errTerm, hnot40]
    · intro tail
      simp [Elixir.Cordial.Wire.AFCFrame.«take_raw/2», Elixir.Cordial.Error.«new/2»,
        errTerm, hnot40]
  · have hge40 : (40 : Int) ≤ (max : Int) := by omega
    by_cases hlt40 : bs.length < 40
    · right; left
      have hlt40' : (bs.length : Int) < 40 := by omega
      simp [Elixir.Cordial.Wire.AFCFrame.«take_raw/2», hge40, hlt40']
    · let hdr := bs.take 40
      let r := bs.drop 40
      have hhdr_len : hdr.length = 40 := by simp [hdr]; omega
      have hr_len : r.length + 40 = bs.length := by simp [r]; omega
      have hmb_hdr : Lynx.Term.Bitstring.matchBinary (bin bs) (.integer 40) 8 =
          some (bin hdr, bin r) := matchBinary_prefix bs 40 (by omega)
      have hmb_hdr_app : ∀ tail : List UInt8,
          Lynx.Term.Bitstring.matchBinary (bin (bs ++ tail)) (.integer 40) 8 =
            some (bin hdr, bin (r ++ tail)) := by
        intro tail
        have h := matchBinary_prefix (bs ++ tail) 40 (by simp; omega)
        have htake : (bs ++ tail).take 40 = hdr := List.take_append_of_le_length (by omega)
        have hdrop : (bs ++ tail).drop 40 = r ++ tail := List.drop_append_of_le_length (by omega)
        rw [htake, hdrop] at h; exact h
      have hmt_r := matchTail_aligned r
      have hnot40 : ¬ (bs.length : Int) < 40 := by omega
      have hnot40_app : ∀ tail : List UInt8, ¬ ((bs.length : Int) + (tail.length : Int)) < 40 := by
        intro tail; omega
      rcases afc_decode_header_cases hdr hhdr_len max (by omega) with
        ⟨entire_len, this_len, pkt, op, ht40, het, hlemax, hnot_op2, hdec_hdr⟩ | ⟨detail, herr_hdr⟩
      · let body_sz : Nat := entire_len - 40
        have hsub_body : ((entire_len : Int) - 40) = (body_sz : Int) := by omega
        by_cases hshort : r.length < body_sz
        · right; left
          have hshort' : (r.length : Int) < (body_sz : Int) := by omega
          simp [Elixir.Cordial.Wire.AFCFrame.«take_raw/2»,
            hge40, hnot40, hmb_hdr, hmt_r, Lynx.Term.Bitstring.extract,
            hdec_hdr, Lynx.Term.getMapKeys, hsub_body, hshort']
        · left
          have hle_r : body_sz ≤ r.length := by omega
          have hnot_short : ¬ (r.length : Int) < (body_sz : Int) := by omega
          let body := r.take body_sz
          let rem := r.drop body_sz
          have hbody_len : body.length = body_sz := by simp [body]; omega
          let hdr_sz : Nat := this_len - 40
          let data_sz : Nat := entire_len - this_len
          have hsub_h : ((this_len : Int) - 40) = (hdr_sz : Int) := by omega
          have hsub_d : ((entire_len : Int) - (this_len : Int)) = (data_sz : Int) := by omega
          have hmb_body := matchBinary_prefix r body_sz hle_r
          have hmt_rem := matchTail_aligned rem
          let hp := body.take hdr_sz
          let dp := body.drop hdr_sz
          have hdp_len : dp.length = data_sz := by simp [dp, hbody_len, body_sz, hdr_sz, data_sz]; omega
          have hmb_hp : Lynx.Term.Bitstring.matchBinary (bin body) (.integer hdr_sz) 8 =
              some (bin hp, bin dp) := matchBinary_prefix body hdr_sz (by omega)
          have hmt_dp : Lynx.Term.Bitstring.matchTail (bin dp) (.integer data_sz) 8 = Bool.true := by
            rw [← hdp_len]; exact matchTail_size dp
          let frame : Lynx.Term :=
            .map [(.atom "__struct__", .atom "Elixir.Cordial.Wire.AFCFrame"),
              (.atom "operation", .integer op),
              (.atom "packet_num", .integer pkt),
              (.atom "header_payload", bin hp),
              (.atom "data_payload", bin dp)]
          have hdec_body :
              Elixir.Cordial.Wire.AFCFrame.«decode_body/2»
                (.map [(.atom "entire_length", .integer entire_len),
                       (.atom "this_length", .integer this_len),
                       (.atom "packet_num", .integer pkt),
                       (.atom "operation", .integer op)])
                (bin body) = .ok (.tuple #[.atom "ok", frame]) := by
            have ht40' : (40 : Int) ≤ (this_len : Int) := by omega
            have het' : (this_len : Int) ≤ (entire_len : Int) := by omega
            by_cases h2 : (op : Int) = 2
            · have h40 : (this_len : Int) = 40 := by omega
              have he40 : (40 : Int) ≤ (entire_len : Int) := by omega
              have hsub_h0 : (0 : Int) = (hdr_sz : Int) := by omega
              have hbd : (body_sz : Int) = (data_sz : Int) := by omega
              simp [Elixir.Cordial.Wire.AFCFrame.«decode_body/2»,
                Lynx.Term.getMapKeys, hbody_len, hsub_body, hsub_h0, hbd,
                he40, h2, h40, hmb_hp, hmt_dp, Lynx.Term.Bitstring.extract, frame]
            · simp [Elixir.Cordial.Wire.AFCFrame.«decode_body/2»,
                Lynx.Term.getMapKeys, hbody_len, hsub_body, hsub_h, hsub_d,
                ht40', het', h2, hmb_hp, hmt_dp, Lynx.Term.Bitstring.extract, frame]
          refine ⟨frame, rem, by simp [rem]; omega, ?_, ?_⟩
          · simp [Elixir.Cordial.Wire.AFCFrame.«take_raw/2»,
              hge40, hnot40, hmb_hdr, hmt_r, Lynx.Term.Bitstring.extract,
              hdec_hdr, Lynx.Term.getMapKeys, hsub_body, hnot_short, hmb_body,
              show r.take body_sz = body from rfl, show r.drop body_sz = rem from rfl,
              hmt_rem, hdec_body]
          · intro tail
            have hnot_short_t : ¬ ((r.length : Int) + (tail.length : Int)) < (body_sz : Int) := by omega
            have hmb_b_t := matchBinary_prefix (r ++ tail) body_sz (by simp; omega)
            have htake_t : (r ++ tail).take body_sz = body := List.take_append_of_le_length hle_r
            have hdrop_t : (r ++ tail).drop body_sz = rem ++ tail := List.drop_append_of_le_length hle_r
            rw [htake_t, hdrop_t] at hmb_b_t
            have hmt_rt := matchTail_aligned (r ++ tail)
            have hmt_rem_t := matchTail_aligned (rem ++ tail)
            simp [Elixir.Cordial.Wire.AFCFrame.«take_raw/2»,
              hge40, hnot40_app tail, hmb_hdr_app tail, hmt_rt, Lynx.Term.Bitstring.extract,
              hdec_hdr, Lynx.Term.getMapKeys, hsub_body, hnot_short_t, hmb_b_t, hmt_rem_t, hdec_body]
      · right; right
        refine ⟨detail, ?_, ?_⟩
        · simp [Elixir.Cordial.Wire.AFCFrame.«take_raw/2»,
            hge40, hnot40, hmb_hdr, hmt_r, Lynx.Term.Bitstring.extract, herr_hdr, errTerm]
        · intro tail
          have hmt_rt := matchTail_aligned (r ++ tail)
          simp [Elixir.Cordial.Wire.AFCFrame.«take_raw/2»,
            hge40, hnot40_app tail, hmb_hdr_app tail, hmt_rt, Lynx.Term.Bitstring.extract,
            herr_hdr, errTerm]

/-! ## Unified `Buffer.take_one`, `Buffer.drain`, and `Buffer.feed` theorems -/

private theorem take_one_spec (fmt : Lynx.Term)
    (hfmt : fmt = .atom "mux" ∨ fmt = .atom "length" ∨ fmt = .atom "null" ∨ fmt = .atom "afc")
    (bs : List UInt8) (max : Nat) :
    (∃ (frame : Lynx.Term) (rest : List UInt8),
      rest.length < bs.length ∧
      Elixir.Cordial.Wire.Buffer.«take_one/3» fmt (bin bs) (.integer max) =
        .ok (.tuple #[.atom "ok", frame, bin rest]) ∧
      ∀ tail : List UInt8,
        Elixir.Cordial.Wire.Buffer.«take_one/3» fmt (bin (bs ++ tail)) (.integer max) =
          .ok (.tuple #[.atom "ok", frame, bin (rest ++ tail)])) ∨
    Elixir.Cordial.Wire.Buffer.«take_one/3» fmt (bin bs) (.integer max) =
      .ok (.tuple #[.atom "more", bin bs]) ∨
    (∃ detail : Lynx.Term,
      Elixir.Cordial.Wire.Buffer.«take_one/3» fmt (bin bs) (.integer max) = .ok (errTerm detail) ∧
      ∀ tail : List UInt8,
        Elixir.Cordial.Wire.Buffer.«take_one/3» fmt (bin (bs ++ tail)) (.integer max) =
          .ok (errTerm detail)) := by
  rcases hfmt with rfl | rfl | rfl | rfl
  · exact mux_take_spec bs max
  · exact length_take_spec bs max
  · exact null_take_spec bs max
  · exact afc_take_spec bs max

private theorem drain_spec (fmt : Lynx.Term)
    (hfmt : fmt = .atom "mux" ∨ fmt = .atom "length" ∨ fmt = .atom "null" ∨ fmt = .atom "afc")
    (max : Nat) :
    ∀ n : Nat, ∀ bs : List UInt8, bs.length = n →
      (∃ (fs : List Lynx.Term) (rest : List UInt8),
        ∀ acc : List Lynx.Term,
          Elixir.Cordial.Wire.Buffer.«drain/4» fmt (bin bs) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "ok", Lynx.Term.list (fs ++ acc), bin rest])) ∨
      (∃ (fs : List Lynx.Term) (detail : Lynx.Term),
        ∀ acc : List Lynx.Term,
          Elixir.Cordial.Wire.Buffer.«drain/4» fmt (bin bs) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "error", Lynx.Term.list (fs ++ acc), errObj detail])) := by
  intro n
  refine Nat.strongRecOn n fun n ih bs hlen => ?_
  rcases take_one_spec fmt hfmt bs max with ⟨frame, rest, hlt, hok, _⟩ | hmore | ⟨detail, herr, _⟩
  · have hlt' : rest.length < n := by omega
    rcases ih rest.length hlt' rest rfl with ⟨fs, rem, hrem⟩ | ⟨fs, detail, herr⟩
    · left
      refine ⟨fs ++ [frame], rem, fun acc => ?_⟩
      rw [Elixir.Cordial.Wire.Buffer.«drain/4»]
      simp only [hok, bind, Except.bind]
      change Elixir.Cordial.Wire.Buffer.«drain/4» fmt (bin rest) (.integer max)
          (Lynx.Term.list (frame :: acc)) = _
      rw [hrem (frame :: acc)]
      simp only [List.append_assoc, List.singleton_append]
    · right
      refine ⟨fs ++ [frame], detail, fun acc => ?_⟩
      rw [Elixir.Cordial.Wire.Buffer.«drain/4»]
      simp only [hok, bind, Except.bind]
      change Elixir.Cordial.Wire.Buffer.«drain/4» fmt (bin rest) (.integer max)
          (Lynx.Term.list (frame :: acc)) = _
      rw [herr (frame :: acc)]
      simp only [List.append_assoc, List.singleton_append]
  · left
    refine ⟨[], bs, fun acc => ?_⟩
    rw [Elixir.Cordial.Wire.Buffer.«drain/4»]
    simp only [hmore, bind, Except.bind, pure, Except.pure, List.nil_append]
  · right
    refine ⟨[], detail, fun acc => ?_⟩
    rw [Elixir.Cordial.Wire.Buffer.«drain/4»]
    simp only [herr, errTerm, bind, Except.bind, pure, Except.pure, List.nil_append]

private theorem drain_frag (fmt : Lynx.Term)
    (hfmt : fmt = .atom "mux" ∨ fmt = .atom "length" ∨ fmt = .atom "null" ∨ fmt = .atom "afc")
    (max : Nat) (b : List UInt8) :
    ∀ n : Nat, ∀ a : List UInt8, a.length = n →
      ∀ acc : List Lynx.Term,
        (∃ (fs1 fs2 : List Lynx.Term) (r1 r2 : List UInt8),
          Elixir.Cordial.Wire.Buffer.«drain/4» fmt (bin a) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "ok", Lynx.Term.list (fs1 ++ acc), bin r1]) ∧
          Elixir.Cordial.Wire.Buffer.«drain/4» fmt (bin (r1 ++ b)) (.integer max) (Lynx.Term.list []) =
            .ok (.tuple #[.atom "ok", Lynx.Term.list fs2, bin r2]) ∧
          Elixir.Cordial.Wire.Buffer.«drain/4» fmt (bin (a ++ b)) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "ok", Lynx.Term.list (fs2 ++ fs1 ++ acc), bin r2])) ∨
        (∃ (fs1 fs2 : List Lynx.Term) (r1 : List UInt8) (detail : Lynx.Term),
          Elixir.Cordial.Wire.Buffer.«drain/4» fmt (bin a) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "ok", Lynx.Term.list (fs1 ++ acc), bin r1]) ∧
          Elixir.Cordial.Wire.Buffer.«drain/4» fmt (bin (r1 ++ b)) (.integer max) (Lynx.Term.list []) =
            .ok (.tuple #[.atom "error", Lynx.Term.list fs2, errObj detail]) ∧
          Elixir.Cordial.Wire.Buffer.«drain/4» fmt (bin (a ++ b)) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "error", Lynx.Term.list (fs2 ++ fs1 ++ acc), errObj detail])) ∨
        (∃ (fs1 : List Lynx.Term) (detail : Lynx.Term),
          Elixir.Cordial.Wire.Buffer.«drain/4» fmt (bin a) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "error", Lynx.Term.list (fs1 ++ acc), errObj detail]) ∧
          Elixir.Cordial.Wire.Buffer.«drain/4» fmt (bin (a ++ b)) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "error", Lynx.Term.list (fs1 ++ acc), errObj detail])) := by
  intro n
  refine Nat.strongRecOn n fun n ih a hlen acc => ?_
  rcases take_one_spec fmt hfmt a max with ⟨frame, rest, hlt, hok, hok_app⟩ | hmore | ⟨detail, herr, herr_app⟩
  · have hlt' : rest.length < n := by omega
    have hstep_a :
        Elixir.Cordial.Wire.Buffer.«drain/4» fmt (bin a) (.integer max) (Lynx.Term.list acc) =
        Elixir.Cordial.Wire.Buffer.«drain/4» fmt (bin rest) (.integer max) (Lynx.Term.list (frame :: acc)) := by
      rw [Elixir.Cordial.Wire.Buffer.«drain/4»]
      simp only [hok, bind, Except.bind]
    have hstep_ab :
        Elixir.Cordial.Wire.Buffer.«drain/4» fmt (bin (a ++ b)) (.integer max) (Lynx.Term.list acc) =
        Elixir.Cordial.Wire.Buffer.«drain/4» fmt (bin (rest ++ b)) (.integer max) (Lynx.Term.list (frame :: acc)) := by
      rw [Elixir.Cordial.Wire.Buffer.«drain/4»]
      simp only [hok_app b, bind, Except.bind]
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
        Elixir.Cordial.Wire.Buffer.«drain/4» fmt (bin a) (.integer max) (Lynx.Term.list acc) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list ([] ++ acc), bin a]) := by
      rw [Elixir.Cordial.Wire.Buffer.«drain/4»]
      simp only [hmore, bind, Except.bind, pure, Except.pure, List.nil_append]
    rcases drain_spec fmt hfmt max (a ++ b).length (a ++ b) rfl with ⟨fs2, r2, hrem⟩ | ⟨fs2, detail, herr⟩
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
    · rw [Elixir.Cordial.Wire.Buffer.«drain/4»]
      simp only [herr, errTerm, bind, Except.bind, pure, Except.pure, List.nil_append]
    · rw [Elixir.Cordial.Wire.Buffer.«drain/4»]
      simp only [herr_app b, errTerm, bind, Except.bind, pure, Except.pure, List.nil_append]

private def bufMap (fmt : Lynx.Term) (data : List UInt8) (max : Nat) : Lynx.Term :=
  .map [(.atom "__struct__", .atom "Elixir.Cordial.Wire.Buffer"),
    (.atom "format", fmt),
    (.atom "data", bin data),
    (.atom "max_frame_size", .integer max)]

private theorem feed_eq_drain (fmt : Lynx.Term)
    (hfmt : fmt = .atom "mux" ∨ fmt = .atom "length" ∨ fmt = .atom "null" ∨ fmt = .atom "afc")
    (init chunk : List UInt8) (max : Nat) :
    Elixir.Cordial.Wire.Buffer.«feed/2» (bufMap fmt init max) (bin chunk) =
      (do
        let res ← Elixir.Cordial.Wire.Buffer.«drain/4» fmt (bin (init ++ chunk)) (.integer max) Lynx.Term.nil
        match res with
        | .tuple ⟨[.atom "ok", rev, rest]⟩ => do
          let frames ← Erlang.lists.«reverse/1» rev
          let nextBuf ← Erlang.maps.«update/3» (.atom "data") rest (bufMap fmt init max)
          pure (.tuple #[.atom "ok", frames, nextBuf])
        | .tuple ⟨[.atom "error", rev, err]⟩ => do
          let frames ← Erlang.lists.«reverse/1» rev
          pure (.tuple #[.atom "error", frames, err])
        | other => Except.error (.error (.tuple #[.atom "case_clause", other]))) := by
  have hmem : Lynx.Term.isMember fmt [.atom "mux", .atom "length", .atom "null", .atom "afc"] = Lynx.Term.true := by
    rcases hfmt with rfl | rfl | rfl | rfl <;> rfl
  have hcat :
      (Except.bind (Lynx.Term.Bitstring.binarySegment (bin init) (.atom "all") 8)
        (fun s => Except.bind (Lynx.Term.Bitstring.binarySegment (bin chunk) (.atom "all") 8)
          (fun t => Lynx.Term.Bitstring.append s t))) = .ok (bin (init ++ chunk)) := by
    simp only [bin, Lynx.Term.Bitstring.binarySegment_aligned, Except.bind,
      Lynx.Term.Bitstring.append_bytes]
  have hkeys :
      Lynx.Term.getMapKeys
        [.atom "__struct__", .atom "data", .atom "format", .atom "max_frame_size"]
        (bufMap fmt init max) =
      [.atom "Elixir.Cordial.Wire.Buffer", bin init, fmt, .integer max] := by
    simp [bufMap, Lynx.Term.getMapKeys]
  have his_map : Erlang.erlang.«is_map/1» (bufMap fmt init max) = .ok Lynx.Term.true := rfl
  simp only [Elixir.Cordial.Wire.Buffer.«feed/2», hkeys, hmem, is_binary_bin, his_map,
    Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.tryWith, Lynx.Term.true]
  simp only [hcat]
  rfl

private theorem update_bufMap (fmt : Lynx.Term) (init rest : List UInt8) (max : Nat) :
    Erlang.maps.«update/3» (.atom "data") (bin rest) (bufMap fmt init max) =
      .ok (bufMap fmt rest max) := by
  simp [bufMap, Erlang.maps.«update/3», Lynx.Term.mapPut]

/-! ## Top-level Lynx law theorems -/

theorem buffer_feed_total (format initial max_size chunk : Lynx.Term)
    (requires :
      Elixir.Cordial.WireLawsTest.«buffer_feed_total:requires/4»
        format initial max_size chunk = .ok Lynx.Term.true) :
    Elixir.Cordial.WireLawsTest.«buffer_feed_total:ensures/4»
        format initial max_size chunk = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.WireLawsTest.«buffer_feed_total:requires/4»] at requires
  rcases requires with ⟨⟨⟨⟨hfmt_m, hinit_bin⟩, hchunk_bin⟩, hmax_int⟩, hmax0⟩
  have hfmt : format = .atom "mux" ∨ format = .atom "length" ∨ format = .atom "null" ∨ format = .atom "afc" := by
    by_cases h1 : format = .atom "mux"
    · exact Or.inl h1
    · by_cases h2 : format = .atom "length"
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : format = .atom "null"
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr (hfmt_m h1 h2 h3)))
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
  have hfeed := feed_eq_drain format hfmt ibs cbs mn
  rcases drain_spec format hfmt mn (ibs ++ cbs).length (ibs ++ cbs) rfl with ⟨fs, rest, hrem⟩ | ⟨fs, detail, herr⟩
  · have hdrain : Elixir.Cordial.Wire.Buffer.«drain/4» format (bin (ibs ++ cbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", Lynx.Term.list fs, bin rest]) := by
      simpa using hrem []
    have hfeed_ok :
        Elixir.Cordial.Wire.Buffer.«feed/2» (bufMap format ibs mn) (bin cbs) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list fs.reverse, bufMap format rest mn]) := by
      rw [hfeed, hdrain]
      simp [reverse1_list, update_bufMap]
    simp only [Elixir.Cordial.WireLawsTest.«buffer_feed_total:ensures/4»]
    change (do
      let lynxGenerated0 ← Elixir.Cordial.Wire.Buffer.«feed/2» (bufMap format ibs mn) (bin cbs)
      _) = .ok Lynx.Term.true
    rw [hfeed_ok]
    simp [bufMap, Lynx.Term.getMapKeys, Erlang.erlang.«and/2»]
  · have hdrain : Elixir.Cordial.Wire.Buffer.«drain/4» format (bin (ibs ++ cbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list fs, errObj detail]) := by
      simpa using herr []
    have hfeed_err :
        Elixir.Cordial.Wire.Buffer.«feed/2» (bufMap format ibs mn) (bin cbs) =
          .ok (.tuple #[.atom "error", Lynx.Term.list fs.reverse, errObj detail]) := by
      rw [hfeed, hdrain]
      simp [reverse1_list]
    simp only [Elixir.Cordial.WireLawsTest.«buffer_feed_total:ensures/4»]
    change (do
      let lynxGenerated0 ← Elixir.Cordial.Wire.Buffer.«feed/2» (bufMap format ibs mn) (bin cbs)
      _) = .ok Lynx.Term.true
    rw [hfeed_err]
    simp [errObj, Lynx.Term.getMapKeys]

theorem buffer_fragmentation_invariance (format initial max_size a b : Lynx.Term)
    (requires :
      Elixir.Cordial.WireLawsTest.«buffer_fragmentation_invariance:requires/5»
        format initial max_size a b = .ok Lynx.Term.true) :
    Elixir.Cordial.WireLawsTest.«buffer_fragmentation_invariance:ensures/5»
        format initial max_size a b = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.WireLawsTest.«buffer_fragmentation_invariance:requires/5»] at requires
  rcases requires with ⟨⟨⟨⟨⟨hfmt_m, hinit_bin⟩, ha_bin⟩, hb_bin⟩, hmax_int⟩, hmax0⟩
  have hfmt : format = .atom "mux" ∨ format = .atom "length" ∨ format = .atom "null" ∨ format = .atom "afc" := by
    by_cases h1 : format = .atom "mux"
    · exact Or.inl h1
    · by_cases h2 : format = .atom "length"
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : format = .atom "null"
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr (hfmt_m h1 h2 h3)))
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
      (Except.bind (Lynx.Term.Bitstring.binarySegment (bin abs) (.atom "all") 8)
        (fun s => Except.bind (Lynx.Term.Bitstring.binarySegment (bin bbs) (.atom "all") 8)
          (fun t => Lynx.Term.Bitstring.append s t))) = .ok (bin (abs ++ bbs)) := by
    simp only [bin, Lynx.Term.Bitstring.binarySegment_aligned, Except.bind,
      Lynx.Term.Bitstring.append_bytes]
  have hfeed_comb := feed_eq_drain format hfmt ibs (abs ++ bbs) mn
  have hfeed_a := feed_eq_drain format hfmt ibs abs mn
  have hassoc : ibs ++ (abs ++ bbs) = (ibs ++ abs) ++ bbs := (List.append_assoc ibs abs bbs).symm
  rw [hassoc] at hfeed_comb
  rcases drain_frag format hfmt mn bbs (ibs ++ abs).length (ibs ++ abs) rfl [] with
    ⟨fs1, fs2, r1, r2, ha, hb, hab⟩ | ⟨fs1, fs2, r1, detail, ha, hb, hab⟩ | ⟨fs1, detail, ha, hab⟩
  · have ha' : Elixir.Cordial.Wire.Buffer.«drain/4» format (bin (ibs ++ abs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", Lynx.Term.list fs1, bin r1]) := by simpa using ha
    have hb' : Elixir.Cordial.Wire.Buffer.«drain/4» format (bin (r1 ++ bbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", Lynx.Term.list fs2, bin r2]) := by simpa using hb
    have hab' : Elixir.Cordial.Wire.Buffer.«drain/4» format (bin ((ibs ++ abs) ++ bbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", Lynx.Term.list (fs2 ++ fs1), bin r2]) := by simpa using hab
    have hf_comb :
        Elixir.Cordial.Wire.Buffer.«feed/2» (bufMap format ibs mn) (bin (abs ++ bbs)) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list (fs2 ++ fs1).reverse, bufMap format r2 mn]) := by
      rw [hfeed_comb, hab']; simp [reverse1_list, update_bufMap]
    have hf_a :
        Elixir.Cordial.Wire.Buffer.«feed/2» (bufMap format ibs mn) (bin abs) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list fs1.reverse, bufMap format r1 mn]) := by
      rw [hfeed_a, ha']; simp [reverse1_list, update_bufMap]
    have hf_b :
        Elixir.Cordial.Wire.Buffer.«feed/2» (bufMap format r1 mn) (bin bbs) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list fs2.reverse, bufMap format r2 mn]) := by
      rw [feed_eq_drain format hfmt r1 bbs mn, hb']; simp [reverse1_list, update_bufMap]
    simp only [Elixir.Cordial.WireLawsTest.«buffer_fragmentation_invariance:ensures/5»]
    change (do
      let _6 ← Except.bind (Lynx.Term.Bitstring.binarySegment (bin abs) (.atom "all") 8)
        (fun s => Except.bind (Lynx.Term.Bitstring.binarySegment (bin bbs) (.atom "all") 8)
          (fun t => Lynx.Term.Bitstring.append s t))
      let comb ← Elixir.Cordial.Wire.Buffer.«feed/2» (bufMap format ibs mn) _6
      let chunked ← (do
        let r ← Elixir.Cordial.Wire.Buffer.«feed/2» (bufMap format ibs mn) (bin abs)
        match r with
        | Lynx.Term.tuple ⟨[Lynx.Term.atom "ok", f1, b1]⟩ => do
          let r2 ← Elixir.Cordial.Wire.Buffer.«feed/2» b1 (bin bbs)
          match r2 with
          | Lynx.Term.tuple ⟨[Lynx.Term.atom "ok", f2, b2]⟩ => do
            let f12 ← Erlang.erlang.«++/2» f1 f2
            pure (Lynx.Term.tuple #[Lynx.Term.atom "ok", f12, b2])
          | Lynx.Term.tuple ⟨[Lynx.Term.atom "error", f2, err]⟩ => do
            let f12 ← Erlang.erlang.«++/2» f1 f2
            pure (Lynx.Term.tuple #[Lynx.Term.atom "error", f12, err])
          | x => Except.error (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "case_clause", x]))
        | err@(Lynx.Term.tuple ⟨[Lynx.Term.atom "error", _, _]⟩) =>
          pure err
        | x => Except.error (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "case_clause", x])))
      Erlang.erlang.«=:=/2» comb chunked) = .ok Lynx.Term.true
    rw [hcat_ab]
    simp only [bind, Except.bind, pure, Except.pure, hf_comb, hf_a, hf_b,
      Erlang.erlang.«++/2_lists», List.reverse_append, Erlang.erlang.«=:=/2_self»]
  · have ha' : Elixir.Cordial.Wire.Buffer.«drain/4» format (bin (ibs ++ abs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", Lynx.Term.list fs1, bin r1]) := by simpa using ha
    have hb' : Elixir.Cordial.Wire.Buffer.«drain/4» format (bin (r1 ++ bbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list fs2, errObj detail]) := by simpa using hb
    have hab' : Elixir.Cordial.Wire.Buffer.«drain/4» format (bin ((ibs ++ abs) ++ bbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list (fs2 ++ fs1), errObj detail]) := by simpa using hab
    have hf_comb :
        Elixir.Cordial.Wire.Buffer.«feed/2» (bufMap format ibs mn) (bin (abs ++ bbs)) =
          .ok (.tuple #[.atom "error", Lynx.Term.list (fs2 ++ fs1).reverse, errObj detail]) := by
      rw [hfeed_comb, hab']; simp [reverse1_list]
    have hf_a :
        Elixir.Cordial.Wire.Buffer.«feed/2» (bufMap format ibs mn) (bin abs) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list fs1.reverse, bufMap format r1 mn]) := by
      rw [hfeed_a, ha']; simp [reverse1_list, update_bufMap]
    have hf_b :
        Elixir.Cordial.Wire.Buffer.«feed/2» (bufMap format r1 mn) (bin bbs) =
          .ok (.tuple #[.atom "error", Lynx.Term.list fs2.reverse, errObj detail]) := by
      rw [feed_eq_drain format hfmt r1 bbs mn, hb']; simp [reverse1_list]
    simp only [Elixir.Cordial.WireLawsTest.«buffer_fragmentation_invariance:ensures/5»]
    change (do
      let _6 ← Except.bind (Lynx.Term.Bitstring.binarySegment (bin abs) (.atom "all") 8)
        (fun s => Except.bind (Lynx.Term.Bitstring.binarySegment (bin bbs) (.atom "all") 8)
          (fun t => Lynx.Term.Bitstring.append s t))
      let comb ← Elixir.Cordial.Wire.Buffer.«feed/2» (bufMap format ibs mn) _6
      let chunked ← (do
        let r ← Elixir.Cordial.Wire.Buffer.«feed/2» (bufMap format ibs mn) (bin abs)
        match r with
        | Lynx.Term.tuple ⟨[Lynx.Term.atom "ok", f1, b1]⟩ => do
          let r2 ← Elixir.Cordial.Wire.Buffer.«feed/2» b1 (bin bbs)
          match r2 with
          | Lynx.Term.tuple ⟨[Lynx.Term.atom "ok", f2, b2]⟩ => do
            let f12 ← Erlang.erlang.«++/2» f1 f2
            pure (Lynx.Term.tuple #[Lynx.Term.atom "ok", f12, b2])
          | Lynx.Term.tuple ⟨[Lynx.Term.atom "error", f2, err]⟩ => do
            let f12 ← Erlang.erlang.«++/2» f1 f2
            pure (Lynx.Term.tuple #[Lynx.Term.atom "error", f12, err])
          | x => Except.error (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "case_clause", x]))
        | err@(Lynx.Term.tuple ⟨[Lynx.Term.atom "error", _, _]⟩) =>
          pure err
        | x => Except.error (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "case_clause", x])))
      Erlang.erlang.«=:=/2» comb chunked) = .ok Lynx.Term.true
    rw [hcat_ab]
    simp only [bind, Except.bind, pure, Except.pure, hf_comb, hf_a, hf_b,
      Erlang.erlang.«++/2_lists», List.reverse_append, Erlang.erlang.«=:=/2_self»]
  · have ha' : Elixir.Cordial.Wire.Buffer.«drain/4» format (bin (ibs ++ abs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list fs1, errObj detail]) := by simpa using ha
    have hab' : Elixir.Cordial.Wire.Buffer.«drain/4» format (bin ((ibs ++ abs) ++ bbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list fs1, errObj detail]) := by simpa using hab
    have hf_comb :
        Elixir.Cordial.Wire.Buffer.«feed/2» (bufMap format ibs mn) (bin (abs ++ bbs)) =
          .ok (.tuple #[.atom "error", Lynx.Term.list fs1.reverse, errObj detail]) := by
      rw [hfeed_comb, hab']; simp [reverse1_list]
    have hf_a :
        Elixir.Cordial.Wire.Buffer.«feed/2» (bufMap format ibs mn) (bin abs) =
          .ok (.tuple #[.atom "error", Lynx.Term.list fs1.reverse, errObj detail]) := by
      rw [hfeed_a, ha']; simp [reverse1_list]
    simp only [Elixir.Cordial.WireLawsTest.«buffer_fragmentation_invariance:ensures/5»]
    change (do
      let _6 ← Except.bind (Lynx.Term.Bitstring.binarySegment (bin abs) (.atom "all") 8)
        (fun s => Except.bind (Lynx.Term.Bitstring.binarySegment (bin bbs) (.atom "all") 8)
          (fun t => Lynx.Term.Bitstring.append s t))
      let comb ← Elixir.Cordial.Wire.Buffer.«feed/2» (bufMap format ibs mn) _6
      let chunked ← (do
        let r ← Elixir.Cordial.Wire.Buffer.«feed/2» (bufMap format ibs mn) (bin abs)
        match r with
        | Lynx.Term.tuple ⟨[Lynx.Term.atom "ok", f1, b1]⟩ => do
          let r2 ← Elixir.Cordial.Wire.Buffer.«feed/2» b1 (bin bbs)
          match r2 with
          | Lynx.Term.tuple ⟨[Lynx.Term.atom "ok", f2, b2]⟩ => do
            let f12 ← Erlang.erlang.«++/2» f1 f2
            pure (Lynx.Term.tuple #[Lynx.Term.atom "ok", f12, b2])
          | Lynx.Term.tuple ⟨[Lynx.Term.atom "error", f2, err]⟩ => do
            let f12 ← Erlang.erlang.«++/2» f1 f2
            pure (Lynx.Term.tuple #[Lynx.Term.atom "error", f12, err])
          | x => Except.error (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "case_clause", x]))
        | err@(Lynx.Term.tuple ⟨[Lynx.Term.atom "error", _, _]⟩) =>
          pure err
        | x => Except.error (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "case_clause", x])))
      Erlang.erlang.«=:=/2» comb chunked) = .ok Lynx.Term.true
    rw [hcat_ab]
    simp only [bind, Except.bind, pure, Except.pure, hf_comb, hf_a,
      Erlang.erlang.«=:=/2_self»]

end BufferProofs
