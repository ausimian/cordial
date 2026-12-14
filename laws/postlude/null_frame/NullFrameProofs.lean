module

public import Lynx
public import Elixir.Cordial.Wire.NullFrame
public import Elixir.Cordial.WireLawsTest

@[expose] public section

namespace NullFrameProofs

private theorem matchTail_aligned (bytes : ByteArray) :
    Lynx.Term.Bitstring.matchTail (.bitstring bytes 0 (Lynx.Term.Bitstring.valid_aligned _))
      (.atom "all") 8 = Bool.true := by
  simp only [Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.bitSize]
  by_cases h : bytes.size = 0 <;> simp [h]

private theorem nul_free_cons {b : UInt8} {bs : List UInt8}
    (h : Elixir.Cordial.WireLawsTest.«nul_free?/1»
      (.bitstring ⟨(b :: bs).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = .ok Lynx.Term.true) :
    b.toNat ≠ 0 ∧ Elixir.Cordial.WireLawsTest.«nul_free?/1»
      (.bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = .ok Lynx.Term.true := by
  unfold Elixir.Cordial.WireLawsTest.«nul_free?/1» at h
  have hme := Lynx.Term.Bitstring.matchEnd_byte b bs (Lynx.Term.Bitstring.valid_aligned _)
  have hmi := Lynx.Term.Bitstring.matchInteger_byte b bs (Lynx.Term.Bitstring.valid_aligned _)
  have hmt := matchTail_aligned ⟨bs.toArray⟩
  simp only [hme, hmi, Lynx.Term.Bitstring.extract, hmt] at h
  cases hb : b.toNat with
  | zero =>
    rw [hb] at h
    simp at h
  | succ k =>
    rw [hb] at h
    exact ⟨by omega, h⟩

private theorem find_null_nul_free (bs : List UInt8) (idx max : Nat)
    (hle : idx + bs.length ≤ max)
    (hnf : Elixir.Cordial.WireLawsTest.«nul_free?/1»
      (.bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = .ok Lynx.Term.true) :
    Elixir.Cordial.Wire.NullFrame.«find_null/3»
      (.bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
      (.integer idx) (.integer max) = .ok (.atom "more") := by
  induction bs generalizing idx with
  | nil =>
    unfold Elixir.Cordial.Wire.NullFrame.«find_null/3»
    simp [Lynx.Term.Bitstring.matchInteger_byte_nil, Lynx.Term.Bitstring.matchEnd_byte_nil,
      Lynx.Term.Bitstring.extract]
  | cons b rest ih =>
    obtain ⟨hne, hnf_rest⟩ := nul_free_cons hnf
    have hlt : (idx : Int) < (max : Int) := by simp at hle; omega
    have hmi := Lynx.Term.Bitstring.matchInteger_byte b rest (Lynx.Term.Bitstring.valid_aligned _)
    have hmt := matchTail_aligned ⟨rest.toArray⟩
    unfold Elixir.Cordial.Wire.NullFrame.«find_null/3»
    simp only [hmi, Lynx.Term.Bitstring.extract, hmt]
    cases hb : b.toNat with
    | zero => exact absurd hb hne
    | succ k =>
      have hstep := ih (idx + 1) (by simp at hle; omega) hnf_rest
      have hidx : ((idx : Int) + 1) = ((idx + 1 : Nat) : Int) := by omega
      have hlt_eval : Erlang.erlang.«</2» (.integer idx) (.integer max) = .ok Lynx.Term.true := by
        simp [hlt]
      change (match Lynx.Term.integer (Int.ofNat (k + 1)) with
        | Lynx.Term.integer 0 => pure (Lynx.Term.tuple #[Lynx.Term.atom "found", Lynx.Term.integer ↑idx])
        | _ =>
          Lynx.Except.guard (Erlang.erlang.«</2» (Lynx.Term.integer ↑idx) (Lynx.Term.integer ↑max))
            (fun _ => do
              let _3 ← Erlang.erlang.«+/2» (Lynx.Term.integer ↑idx) (Lynx.Term.integer 1)
              Elixir.Cordial.Wire.NullFrame.«find_null/3»
                (Lynx.Term.bitstring { data := rest.toArray } 0 (Lynx.Term.Bitstring.valid_aligned _))
                _3 (Lynx.Term.integer ↑max))
            (fun _ => pure (Lynx.Term.atom "too_large"))) = Except.ok (Lynx.Term.atom "more")
      simp only [hlt_eval, Erlang.erlang.«+/2», Lynx.Except.guard,
        Lynx.Except.tryWith, Lynx.Term.true, hidx]
      exact hstep

private theorem find_null_append_zero (bs ts : List UInt8) (idx max : Nat)
    (hle : idx + bs.length ≤ max)
    (hnf : Elixir.Cordial.WireLawsTest.«nul_free?/1»
      (.bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = .ok Lynx.Term.true) :
    Elixir.Cordial.Wire.NullFrame.«find_null/3»
      (.bitstring ⟨(bs ++ (0 : UInt8) :: ts).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
      (.integer idx) (.integer max) =
      .ok (.tuple #[.atom "found", .integer (idx + bs.length)]) := by
  induction bs generalizing idx with
  | nil =>
    unfold Elixir.Cordial.Wire.NullFrame.«find_null/3»
    have hmi := Lynx.Term.Bitstring.matchInteger_byte (0 : UInt8) ts (Lynx.Term.Bitstring.valid_aligned _)
    have hmt := matchTail_aligned ⟨ts.toArray⟩
    simp only [List.nil_append, hmi, Lynx.Term.Bitstring.extract, hmt, List.length_nil]
    rfl
  | cons b rest ih =>
    obtain ⟨hne, hnf_rest⟩ := nul_free_cons hnf
    have hlt : (idx : Int) < (max : Int) := by simp at hle; omega
    have hmi := Lynx.Term.Bitstring.matchInteger_byte b (rest ++ (0 : UInt8) :: ts)
      (Lynx.Term.Bitstring.valid_aligned _)
    have hmt := matchTail_aligned ⟨(rest ++ (0 : UInt8) :: ts).toArray⟩
    unfold Elixir.Cordial.Wire.NullFrame.«find_null/3»
    simp only [List.cons_append, hmi, Lynx.Term.Bitstring.extract, hmt]
    cases hb : b.toNat with
    | zero => exact absurd hb hne
    | succ k =>
      have hstep := ih (idx + 1) (by simp at hle; omega) hnf_rest
      have hidx : ((idx : Int) + 1) = ((idx + 1 : Nat) : Int) := by omega
      have hlt_eval : Erlang.erlang.«</2» (.integer idx) (.integer max) = .ok Lynx.Term.true := by
        simp [hlt]
      have hsum : ((idx + 1 : Nat) : Int) + (rest.length : Int) = (idx : Int) + ((b :: rest).length : Int) := by
        simp only [List.length_cons]; omega
      change (match Lynx.Term.integer (Int.ofNat (k + 1)) with
        | Lynx.Term.integer 0 => pure (Lynx.Term.tuple #[Lynx.Term.atom "found", Lynx.Term.integer ↑idx])
        | _ =>
          Lynx.Except.guard (Erlang.erlang.«</2» (Lynx.Term.integer ↑idx) (Lynx.Term.integer ↑max))
            (fun _ => do
              let _3 ← Erlang.erlang.«+/2» (Lynx.Term.integer ↑idx) (Lynx.Term.integer 1)
              Elixir.Cordial.Wire.NullFrame.«find_null/3»
                (Lynx.Term.bitstring { data := (rest ++ (0 : UInt8) :: ts).toArray } 0
                  (Lynx.Term.Bitstring.valid_aligned _))
                _3 (Lynx.Term.integer ↑max))
            (fun _ => pure (Lynx.Term.atom "too_large"))) =
        Except.ok (Lynx.Term.tuple #[Lynx.Term.atom "found", Lynx.Term.integer (↑idx + ↑(b :: rest).length)])
      simp only [hlt_eval, Erlang.erlang.«+/2», Lynx.Except.guard,
        Lynx.Except.tryWith, Lynx.Term.true, hidx]
      dsimp only [bind, Except.bind]
      rw [hstep, hsum]

theorem null_frame_roundtrip (payload max_size trailing : Lynx.Term)
    (requires :
      Elixir.Cordial.WireLawsTest.«null_frame_roundtrip:requires/3»
        payload max_size trailing = .ok Lynx.Term.true) :
    Elixir.Cordial.WireLawsTest.«null_frame_roundtrip:ensures/3»
        payload max_size trailing = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.WireLawsTest.«null_frame_roundtrip:requires/3»] at requires
  rcases requires with ⟨⟨⟨⟨⟨hpbin, htbin⟩, hmint⟩, hm0⟩, hlen⟩, hnf⟩
  cases payload <;> simp [Erlang.erlang.«is_binary/1»] at hpbin
  rename_i pbytes ptrail pvalid
  have hpt0 : ptrail = 0 := by
    rcases ptrail with ⟨tr, htr⟩
    cases tr with
    | zero => rfl
    | succ _ => simp at hpbin
  subst hpt0
  cases trailing <;> simp [Erlang.erlang.«is_binary/1»] at htbin
  rename_i tbytes ttrail tvalid
  have htt0 : ttrail = 0 := by
    rcases ttrail with ⟨tr, htr⟩
    cases tr with
    | zero => rfl
    | succ _ => simp at htbin
  subst htt0
  cases max_size <;> simp [Erlang.erlang.«is_integer/1»] at hmint
  rename_i m
  simp at hm0
  simp [Erlang.erlang.«byte_size/1»] at hlen
  obtain ⟨mn, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  rcases pbytes with ⟨⟨bs⟩⟩
  rcases tbytes with ⟨⟨ts⟩⟩
  have hlen_bs : bs.length ≤ mn := by simp [ByteArray.size] at hlen; omega
  have hfind_enc :
      Elixir.Cordial.Wire.NullFrame.«find_null/3»
        (.bitstring ⟨bs.toArray⟩ 0 pvalid) (.integer 0) (.integer mn) = .ok (.atom "more") :=
    find_null_nul_free bs 0 mn (by omega) hnf
  have hfind_dec :
      Elixir.Cordial.Wire.NullFrame.«find_null/3»
        (.bitstring ⟨(bs ++ (0 : UInt8) :: ts).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
        (.integer 0) (.integer mn) = .ok (.tuple #[.atom "found", .integer bs.length]) := by
    simpa using find_null_append_zero bs ts 0 mn (by omega) hnf
  have hzero : Lynx.Term.Bitstring.integerSegment (.integer 0) (.integer 8) 1 Bool.false =
      .ok (.bitstring ⟨#[(0 : UInt8)]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) :=
    Lynx.Term.Bitstring.integerSegment_byte 0
  have henc :
      Elixir.Cordial.Wire.NullFrame.«encode_raw/2»
        (.bitstring ⟨bs.toArray⟩ 0 pvalid) (.integer mn) =
      .ok (.tuple #[.atom "ok",
        .bitstring ⟨(bs ++ [(0 : UInt8)]).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)]) := by
    simp [Elixir.Cordial.Wire.NullFrame.«encode_raw/2»,
      Erlang.erlang.«is_binary/1», Erlang.erlang.«is_integer/1»,
      hfind_enc, Lynx.Term.Bitstring.binarySegment_aligned, hzero]
    simp [Except.bind, Lynx.Term.Bitstring.append_bytes]
  have hmb :
      Lynx.Term.Bitstring.matchBinary
        (.bitstring ⟨(bs ++ (0 : UInt8) :: ts).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
        (.integer bs.length) 8 =
      some (.bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _),
        .bitstring ⟨((0 : UInt8) :: ts).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
    have hsz : (ByteArray.mk (bs ++ (0 : UInt8) :: ts).toArray).size = bs.length + ts.length + 1 := by
      simp [ByteArray.size]; omega
    have hle : bs.length * 8 ≤ Lynx.Term.Bitstring.bitSize ⟨(bs ++ (0 : UInt8) :: ts).toArray⟩ 0 := by
      simp only [Lynx.Term.Bitstring.bitSize, hsz]
      by_cases h0 : bs.length + ts.length + 1 = 0
      · omega
      · simp; omega
    simp [Lynx.Term.Bitstring.matchBinary, hle, show bs.length * 8 / 8 = bs.length by omega]
  have hmi0 := Lynx.Term.Bitstring.matchInteger_byte (0 : UInt8) ts
    (Lynx.Term.Bitstring.valid_aligned _)
  have hmt := matchTail_aligned ⟨ts.toArray⟩
  have hdec :
      Elixir.Cordial.Wire.NullFrame.«take_raw/2»
        (.bitstring ⟨(bs ++ (0 : UInt8) :: ts).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
        (.integer mn) =
      .ok (.tuple #[.atom "ok",
        .bitstring ⟨bs.toArray⟩ 0 pvalid,
        .bitstring ⟨ts.toArray⟩ 0 tvalid]) := by
    simp [Elixir.Cordial.Wire.NullFrame.«take_raw/2»,
      Erlang.erlang.«is_binary/1», Erlang.erlang.«is_integer/1»,
      hfind_dec, hmb, hmi0, hmt, Lynx.Term.Bitstring.extract]
  have hcat :
      (Except.bind
        (Lynx.Term.Bitstring.binarySegment
          (.bitstring ⟨(bs ++ [(0 : UInt8)]).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
          (.atom "all") 8)
        (fun seg =>
          Except.bind
            (Lynx.Term.Bitstring.binarySegment (.bitstring ⟨ts.toArray⟩ 0 tvalid) (.atom "all") 8)
            (fun tail => Lynx.Term.Bitstring.append seg tail))) =
      .ok (.bitstring ⟨(bs ++ (0 : UInt8) :: ts).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
    rw [Lynx.Term.Bitstring.binarySegment_aligned, Lynx.Term.Bitstring.binarySegment_aligned]
    simp only [Except.bind, Lynx.Term.Bitstring.append_bytes, List.append_assoc, List.singleton_append]
  simp [Elixir.Cordial.WireLawsTest.«null_frame_roundtrip:ensures/3», henc, hcat, hdec]

end NullFrameProofs
