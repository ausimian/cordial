module

public import Lynx
public import Erlang.lists
public import Elixir.Cordial.Error
public import Elixir.Cordial.Wire.IPv6Frame
public import Elixir.Cordial.CDTunnelIPv6LawsTest

@[expose] public section

namespace IPv6FrameProofs

private def bin (bs : List UInt8) : Lynx.Term :=
  .bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)

private abbrev errObj (detail : Lynx.Term) : Lynx.Term :=
  .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
    (.atom "__exception__", .atom "true"),
    (.atom "reason", .atom "invalid_frame"),
    (.atom "detail", detail)]

private def errTerm (detail : Lynx.Term) : Lynx.Term :=
  .tuple #[.atom "error", errObj detail]

private def u8Bytes (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n % 256)]

private def u16Bytes (n : Nat) : List UInt8 :=
  [UInt8.ofNat ((n / 256) % 256), UInt8.ofNat (n % 256)]

private theorem ui8_ofNat_toNat (x : Nat) (hx : x < 256) : (UInt8.ofNat x).toNat = x := by
  change (BitVec.ofNat 8 x).toNat = x
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hx

private theorem u16Bytes_foldl (n : Nat) (hn : n < 65536) :
    (u16Bytes n).foldl (fun value byte => value * 256 + byte.toNat) 0 = n := by
  simp only [u16Bytes, List.foldl_cons, List.foldl_nil,
    ui8_ofNat_toNat ((n / 256) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat (n % 256) (Nat.mod_lt _ (by decide))]
  omega

private theorem mod256_div_pow_mod2 (m k : Nat) (hk : k < 8) :
    (m % 256) / 2 ^ k % 2 = m / 2 ^ k % 2 := by
  have h256 : 256 = 2 ^ (8 - k) * 2 ^ k := by
    rw [← Nat.pow_add]
    have : 8 - k + k = 8 := by omega
    rw [this]
  have hdvd : 2 ∣ 2 ^ (8 - k) := by
    simpa using Nat.pow_dvd_pow 2 (show 1 ≤ 8 - k by omega)
  rw [h256, Nat.mod_mul_left_div_self, Nat.mod_mod_of_dvd _ hdvd]

private theorem ui8_msb_eq (x j : Nat) (hx : x < 256) (hj : j < 8) :
    (UInt8.ofNat x).toBitVec.getMsbD j = decide ((x / 2 ^ (7 - j)) % 2 = 1) := by
  simp only [BitVec.getMsbD, BitVec.getLsbD, show 8 - 1 - j = 7 - j by omega,
    hj, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  have hval : (UInt8.ofNat x).toBitVec.toNat = x := ui8_ofNat_toNat x hx
  rw [hval]

private theorem integerBits_big_8_eq_toBits (n : Nat) :
    Lynx.Term.Bitstring.integerBits (n : Int) 8 Bool.false =
      Lynx.Term.Bitstring.toBits ⟨(u8Bytes n).toArray⟩ 0 := by
  apply List.ext_getElem
  · rw [Lynx.Term.Bitstring.integerBits_length, Lynx.Term.Bitstring.toBits_length_aligned]
    rfl
  · intro i h1 h2
    simp only [Lynx.Term.Bitstring.integerBits_length] at h1
    simp only [Lynx.Term.Bitstring.integerBits, Lynx.Term.Bitstring.toBits,
      List.getElem_map, List.getElem_range, Bool.false_eq_true, ↓reduceIte]
    have hidx : i / 8 < (ByteArray.mk (u8Bytes n).toArray).size := by
      change i / 8 < 1; omega
    rw [getElem!_pos _ (i / 8) hidx]
    rw [← Int.natCast_shiftRight]
    have hmod : (((n >>> (8 - 1 - i) : Nat) : Int) % 2 == 1) =
        decide ((n / 2 ^ (7 - i)) % 2 = 1) := by
      rw [Nat.shiftRight_eq_div_pow]
      change ((Int.ofNat (n / 2 ^ (7 - i) % 2)) == Int.ofNat 1) = _
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨Int.ofNat.inj, congrArg Int.ofNat⟩
    rw [hmod]
    have hq0 : i / 8 = 0 := by omega
    have hr : i % 8 = i := by omega
    simp only [hq0, hr, ByteArray.getElem_eq_getElem_data, u8Bytes, List.getElem_toArray,
      List.getElem_cons_zero]
    rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) (by omega), mod256_div_pow_mod2 _ _ (by omega)]

private theorem integerBits_big_16_eq_toBits (n : Nat) :
    Lynx.Term.Bitstring.integerBits (n : Int) 16 Bool.false =
      Lynx.Term.Bitstring.toBits ⟨(u16Bytes n).toArray⟩ 0 := by
  apply List.ext_getElem
  · rw [Lynx.Term.Bitstring.integerBits_length, Lynx.Term.Bitstring.toBits_length_aligned]
    rfl
  · intro i h1 h2
    simp only [Lynx.Term.Bitstring.integerBits_length] at h1
    simp only [Lynx.Term.Bitstring.integerBits, Lynx.Term.Bitstring.toBits,
      List.getElem_map, List.getElem_range, Bool.false_eq_true, ↓reduceIte]
    have hidx : i / 8 < (ByteArray.mk (u16Bytes n).toArray).size := by
      change i / 8 < 2; omega
    rw [getElem!_pos _ (i / 8) hidx]
    rw [← Int.natCast_shiftRight]
    have hmod : (((n >>> (16 - 1 - i) : Nat) : Int) % 2 == 1) =
        decide ((n / 2 ^ (15 - i)) % 2 = 1) := by
      rw [Nat.shiftRight_eq_div_pow]
      change ((Int.ofNat (n / 2 ^ (15 - i) % 2)) == Int.ofNat 1) = _
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨Int.ofNat.inj, congrArg Int.ofNat⟩
    rw [hmod]
    have hr : i % 8 < 8 := Nat.mod_lt _ (by decide)
    have hk : 7 - i % 8 < 8 := by omega
    by_cases hq : i / 8 = 0
    · simp only [hq, ByteArray.getElem_eq_getElem_data, u16Bytes, List.getElem_toArray,
        List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add,
        show 8 + (7 - i % 8) = 15 - i by omega]
    · have hq1 : i / 8 = 1 := by omega
      simp only [hq1, ByteArray.getElem_eq_getElem_data, u16Bytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        show 7 - i % 8 = 15 - i by omega]

private theorem integerSegment_u8_big (n : Nat) :
    Lynx.Term.Bitstring.integerSegment (.integer n) (.integer 8) 1 Bool.false =
      .ok (bin (u8Bytes n)) := by
  simp only [Lynx.Term.Bitstring.integerSegment]
  change Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (n : Int) 8 Bool.false)) = _
  rw [integerBits_big_8_eq_toBits, Lynx.Term.Bitstring.ofBits_toBits_aligned]
  rfl

private theorem integerSegment_u16_big (n : Nat) :
    Lynx.Term.Bitstring.integerSegment (.integer n) (.integer 16) 1 Bool.false =
      .ok (bin (u16Bytes n)) := by
  simp only [Lynx.Term.Bitstring.integerSegment]
  change Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (n : Int) 16 Bool.false)) = _
  rw [integerBits_big_16_eq_toBits, Lynx.Term.Bitstring.ofBits_toBits_aligned]
  rfl

@[simp] private theorem is_binary_bin (bs : List UInt8) :
    Erlang.erlang.«is_binary/1» (bin bs) = .ok Lynx.Term.true := rfl

@[simp] private theorem byte_size_bin (bs : List UInt8) :
    Erlang.erlang.«byte_size/1» (bin bs) = .ok (.integer bs.length) := by
  simp [bin, Erlang.erlang.«byte_size/1», ByteArray.size]

private theorem append_bin (a b : List UInt8) :
    Lynx.Term.Bitstring.append (bin a) (bin b) = .ok (bin (a ++ b)) := by
  simp [bin, Lynx.Term.Bitstring.append_bytes]

private theorem binarySegment_bin (bs : List UInt8) :
    Lynx.Term.Bitstring.binarySegment (bin bs) (.atom "all") 8 = .ok (bin bs) :=
  Lynx.Term.Bitstring.binarySegment_aligned ⟨bs.toArray⟩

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

private theorem matchTail_aligned (bs : List UInt8) :
    Lynx.Term.Bitstring.matchTail (bin bs) (.atom "all") 8 = Bool.true := by
  simp only [bin, Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.bitSize]
  by_cases h : (ByteArray.mk bs.toArray).size = 0 <;> simp [h]

private theorem matchTail_size (bs : List UInt8) :
    Lynx.Term.Bitstring.matchTail (bin bs) (.integer bs.length) 8 = Bool.true := by
  have hsz : (ByteArray.mk bs.toArray).size = bs.length := by simp [ByteArray.size]
  simp only [bin, Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.bitSize, hsz]
  by_cases h0 : bs.length = 0 <;> simp [h0]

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

private theorem erlang_div16 (a : Nat) :
    Erlang.erlang.«div/2» (.integer a) (.integer 16) = .ok (.integer ((a / 16 : Nat) : Int)) := by
  have h : Int.tdiv (a : Int) 16 = ((a / 16 : Nat) : Int) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg a)]; omega
  simp only [Erlang.erlang.«div/2», show (16 : Int) ≠ 0 by decide, ↓reduceIte, h]

/-! ## `IPv6Frame.decode_header` and `take_raw` specifications -/

private theorem decode_header_bad_version (hdr : List UInt8) (hlen : hdr.length = 40) (max : Nat)
    (hmax : 40 ≤ max) (b0 : UInt8) (hb0 : hdr.head (by intro h; simp [h] at hlen) = b0)
    (hv : b0.toNat / 16 ≠ 6) :
    Elixir.Cordial.Wire.IPv6Frame.«decode_header/2» (bin hdr) (.integer max) =
      .ok (errTerm (.tuple #[.atom "unexpected_ip_version", .integer (b0.toNat / 16)])) := by
  rcases hdr with _ | ⟨b0', rest0⟩
  · simp at hlen
  simp at hb0; subst hb0
  have hr0_len : rest0.length = 39 := by simp at hlen; omega
  let tc := rest0.take 3
  let s1 := rest0.drop 3
  let lbytes := s1.take 2
  let tail34 := s1.drop 2
  have hs1_len : s1.length = 36 := by simp [s1, hr0_len]
  have hl_len : lbytes.length = 2 := by simp [lbytes, hs1_len]
  have ht34_len : tail34.length = 34 := by simp [tail34, hs1_len]
  have heq_s1 : lbytes ++ tail34 = s1 := List.take_append_drop 2 s1
  let plen : Nat := lbytes.foldl (fun v b => v * 256 + b.toNat) 0
  have hmi0 := matchInteger_byte_bin b0' rest0
  have hmb_tc : Lynx.Term.Bitstring.matchBinary (bin rest0) (.integer 3) 8 =
      some (bin tc, bin s1) := matchBinary_prefix rest0 3 (by omega)
  have hmi_pl : Lynx.Term.Bitstring.matchInteger (bin s1) (.integer 16) 1 Bool.false Bool.false =
      some (.integer plen, bin tail34) := by
    have h := Lynx.Term.Bitstring.matchInteger_bytes lbytes tail34
      (Lynx.Term.Bitstring.valid_aligned _) 16 (by omega)
    simpa only [bin, heq_s1] using h
  have hmt34 : Lynx.Term.Bitstring.matchTail (bin tail34) (.integer 34) 8 = Bool.true := by
    simpa [ht34_len] using matchTail_size tail34
  have hge40 : (40 : Int) ≤ (max : Int) := by omega
  have hv' : ¬ ((b0'.toNat : Int) / 16 = 6) := by omega
  simp [Elixir.Cordial.Wire.IPv6Frame.«decode_header/2», Elixir.Cordial.Error.«new/2»,
    errTerm, hge40, hr0_len, hmi0, hmb_tc, hmi_pl, hmt34, Lynx.Term.Bitstring.extract, hv']

private theorem decode_header_too_large (hdr : List UInt8) (hlen : hdr.length = 40) (max : Nat)
    (hmax : 40 ≤ max) (b0 : UInt8) (hb0 : hdr.head (by intro h; simp [h] at hlen) = b0)
    (hv : b0.toNat / 16 = 6) (plen : Nat)
    (hplen : ((hdr.drop 4).take 2).foldl (fun v b => v * 256 + b.toNat) 0 = plen)
    (hbig : 40 + plen > max) :
    Elixir.Cordial.Wire.IPv6Frame.«decode_header/2» (bin hdr) (.integer max) =
      .ok (errTerm (.atom "frame_too_large")) := by
  rcases hdr with _ | ⟨b0', rest0⟩
  · simp at hlen
  simp at hb0; subst hb0
  have hr0_len : rest0.length = 39 := by simp at hlen; omega
  let tc := rest0.take 3
  let s1 := rest0.drop 3
  let lbytes := s1.take 2
  let tail34 := s1.drop 2
  have hs1_len : s1.length = 36 := by simp [s1, hr0_len]
  have hl_len : lbytes.length = 2 := by simp [lbytes, hs1_len]
  have ht34_len : tail34.length = 34 := by simp [tail34, hs1_len]
  have heq_s1 : lbytes ++ tail34 = s1 := List.take_append_drop 2 s1
  have hplen' : lbytes.foldl (fun v b => v * 256 + b.toNat) 0 = plen := by
    simpa [lbytes, s1] using hplen
  have hmi0 := matchInteger_byte_bin b0' rest0
  have hmb_tc : Lynx.Term.Bitstring.matchBinary (bin rest0) (.integer 3) 8 =
      some (bin tc, bin s1) := matchBinary_prefix rest0 3 (by omega)
  have hmi_pl : Lynx.Term.Bitstring.matchInteger (bin s1) (.integer 16) 1 Bool.false Bool.false =
      some (.integer plen, bin tail34) := by
    have h := Lynx.Term.Bitstring.matchInteger_bytes lbytes tail34
      (Lynx.Term.Bitstring.valid_aligned _) 16 (by omega)
    rw [hplen'] at h
    simpa only [bin, heq_s1] using h
  have hmt34 : Lynx.Term.Bitstring.matchTail (bin tail34) (.integer 34) 8 = Bool.true := by
    simpa [ht34_len] using matchTail_size tail34
  have hge40 : (40 : Int) ≤ (max : Int) := by omega
  have hv' : (b0'.toNat : Int) / 16 = 6 := by omega
  have hbig' : (max : Int) < 40 + (plen : Int) := by omega
  simp [Elixir.Cordial.Wire.IPv6Frame.«decode_header/2», Elixir.Cordial.Error.«new/2»,
    errTerm, hge40, hr0_len, hmi0, hmb_tc, hmi_pl, hmt34, Lynx.Term.Bitstring.extract, hv', hbig']

private theorem decode_header_ok (hdr : List UInt8) (hlen : hdr.length = 40) (max : Nat)
    (hmax : 40 ≤ max) (b0 : UInt8) (hb0 : hdr.head (by intro h; simp [h] at hlen) = b0)
    (hv : b0.toNat / 16 = 6) (plen : Nat)
    (hplen : ((hdr.drop 4).take 2).foldl (fun v b => v * 256 + b.toNat) 0 = plen)
    (hle : 40 + plen ≤ max) :
    Elixir.Cordial.Wire.IPv6Frame.«decode_header/2» (bin hdr) (.integer max) =
      .ok (.tuple #[.atom "ok", .map [
        (.atom "payload_length", .integer plen),
        (.atom "total_length", .integer (40 + (plen : Int)))]]) := by
  rcases hdr with _ | ⟨b0', rest0⟩
  · simp at hlen
  simp at hb0; subst hb0
  have hr0_len : rest0.length = 39 := by simp at hlen; omega
  let tc := rest0.take 3
  let s1 := rest0.drop 3
  let lbytes := s1.take 2
  let tail34 := s1.drop 2
  have hs1_len : s1.length = 36 := by simp [s1, hr0_len]
  have hl_len : lbytes.length = 2 := by simp [lbytes, hs1_len]
  have ht34_len : tail34.length = 34 := by simp [tail34, hs1_len]
  have heq_s1 : lbytes ++ tail34 = s1 := List.take_append_drop 2 s1
  have hplen' : lbytes.foldl (fun v b => v * 256 + b.toNat) 0 = plen := by
    simpa [lbytes, s1] using hplen
  have hmi0 := matchInteger_byte_bin b0' rest0
  have hmb_tc : Lynx.Term.Bitstring.matchBinary (bin rest0) (.integer 3) 8 =
      some (bin tc, bin s1) := matchBinary_prefix rest0 3 (by omega)
  have hmi_pl : Lynx.Term.Bitstring.matchInteger (bin s1) (.integer 16) 1 Bool.false Bool.false =
      some (.integer plen, bin tail34) := by
    have h := Lynx.Term.Bitstring.matchInteger_bytes lbytes tail34
      (Lynx.Term.Bitstring.valid_aligned _) 16 (by omega)
    rw [hplen'] at h
    simpa only [bin, heq_s1] using h
  have hmt34 : Lynx.Term.Bitstring.matchTail (bin tail34) (.integer 34) 8 = Bool.true := by
    simpa [ht34_len] using matchTail_size tail34
  have hge40 : (40 : Int) ≤ (max : Int) := by omega
  have hv' : (b0'.toNat : Int) / 16 = 6 := by omega
  have hnb : ¬ ((max : Int) < 40 + (plen : Int)) := by omega
  simp [Elixir.Cordial.Wire.IPv6Frame.«decode_header/2»,
    hge40, hr0_len, hmi0, hmb_tc, hmi_pl, hmt34, Lynx.Term.Bitstring.extract, hv', hnb]

private theorem take_raw_spec (bs : List UInt8) (max : Nat) (hmax : 40 ≤ max) :
    (∃ (packet rest : List UInt8),
      rest.length < bs.length ∧
      Elixir.Cordial.Wire.IPv6Frame.«take_raw/2» (bin bs) (.integer max) =
        .ok (.tuple #[.atom "ok", bin packet, bin rest]) ∧
      ∀ tail : List UInt8,
        Elixir.Cordial.Wire.IPv6Frame.«take_raw/2» (bin (bs ++ tail)) (.integer max) =
          .ok (.tuple #[.atom "ok", bin packet, bin (rest ++ tail)])) ∨
    (bs.length < max ∧
      Elixir.Cordial.Wire.IPv6Frame.«take_raw/2» (bin bs) (.integer max) =
        .ok (.tuple #[.atom "more", bin bs])) ∨
    (∃ detail : Lynx.Term,
      Elixir.Cordial.Wire.IPv6Frame.«take_raw/2» (bin bs) (.integer max) = .ok (errTerm detail) ∧
      ∀ tail : List UInt8,
        Elixir.Cordial.Wire.IPv6Frame.«take_raw/2» (bin (bs ++ tail)) (.integer max) =
          .ok (errTerm detail)) := by
  have hge40 : (40 : Int) ≤ (max : Int) := by omega
  cases bs with
  | nil =>
    right; left
    refine ⟨by simp; omega, ?_⟩
    simp [Elixir.Cordial.Wire.IPv6Frame.«take_raw/2», hge40]
  | cons b0 rest0 =>
    let bs := b0 :: rest0
    have hbs_len : bs.length = rest0.length + 1 := rfl
    have hdiv_int : ((b0.toNat : Int) / 16) = ((b0.toNat / 16 : Nat) : Int) := by omega
    by_cases hv : b0.toNat / 16 ≠ 6
    · right; right
      have hv' : ¬ ((b0.toNat : Int) / 16 = 6) := by omega
      have hbad_any : ∀ xs : List UInt8,
          Elixir.Cordial.Wire.IPv6Frame.«take_raw/2» (bin (b0 :: xs)) (.integer max) =
            .ok (errTerm (.tuple #[.atom "unexpected_ip_version", .integer (b0.toNat / 16)])) := by
        intro xs
        have hne0_x : ¬ ((xs.length : Int) + 1 = 0) := by omega
        by_cases hlt40 : (b0 :: xs).length < 40
        · have hlt40' : (xs.length : Int) + 1 < 40 := by simp at hlt40; omega
          have hmi0 := matchInteger_byte_bin b0 xs
          have hmt0 := matchTail_aligned xs
          simp [Elixir.Cordial.Wire.IPv6Frame.«take_raw/2»,
            Elixir.Cordial.Wire.IPv6Frame.«check_partial_header/3»,
            Elixir.Cordial.Error.«new/2», errTerm,
            hge40, hne0_x, hlt40', hmi0, hmt0, Lynx.Term.Bitstring.extract, hv']
        · have hnot40 : ¬ ((xs.length : Int) + 1 < 40) := by simp at hlt40; omega
          let hdr := (b0 :: xs).take 40
          let r := (b0 :: xs).drop 40
          have hhdr_len : hdr.length = 40 := by simp [hdr]; omega
          have hhdr_head : hdr.head (by intro h; simp [h] at hhdr_len) = b0 := by
            simp [hdr]
          have hdec := decode_header_bad_version hdr hhdr_len max hmax b0 hhdr_head hv
          have hmb_hdr : Lynx.Term.Bitstring.matchBinary (bin (b0 :: xs)) (.integer 40) 8 =
              some (bin hdr, bin r) := matchBinary_prefix (b0 :: xs) 40 (by omega)
          have hmt_r := matchTail_aligned r
          simp [Elixir.Cordial.Wire.IPv6Frame.«take_raw/2»,
            Elixir.Cordial.Wire.IPv6Frame.«take_complete_header/2»,
            hge40, hne0_x, hnot40, hmb_hdr, hmt_r, Lynx.Term.Bitstring.extract, hdec, errTerm]
      refine ⟨.tuple #[.atom "unexpected_ip_version", .integer (b0.toNat / 16)],
        hbad_any rest0, fun tail => by simpa [List.cons_append] using hbad_any (rest0 ++ tail)⟩
    · have hv6 : b0.toNat / 16 = 6 := Classical.byContradiction hv
      have hv6' : (b0.toNat : Int) / 16 = 6 := by omega
      have hne0_r0 : ¬ ((rest0.length : Int) + 1 = 0) := by omega
      by_cases hlt6 : bs.length < 6
      · right; left
        have hlt40' : (rest0.length : Int) + 1 < 40 := by omega
        have hnot6 : ¬ ((6 : Int) ≤ (rest0.length : Int) + 1) := by omega
        have hmi0 := matchInteger_byte_bin b0 rest0
        have hmt0 := matchTail_aligned rest0
        refine ⟨by simp; omega, ?_⟩
        simp [Elixir.Cordial.Wire.IPv6Frame.«take_raw/2»,
          Elixir.Cordial.Wire.IPv6Frame.«check_partial_header/3»,
          Elixir.Cordial.Wire.IPv6Frame.«check_partial_length/3»,
          hge40, hne0_r0, hlt40', hmi0, hmt0, Lynx.Term.Bitstring.extract, hv6', hnot6]
      · let lbytes := (bs.drop 4).take 2
        let plen : Nat := lbytes.foldl (fun v b => v * 256 + b.toNat) 0
        have hl_len : lbytes.length = 2 := by simp [lbytes]; omega
        by_cases hbig : 40 + plen > max
        · right; right
          have hbig_any : ∀ tail : List UInt8,
              Elixir.Cordial.Wire.IPv6Frame.«take_raw/2» (bin (bs ++ tail)) (.integer max) =
                .ok (errTerm (.atom "frame_too_large")) := by
            intro tail
            let bs' := bs ++ tail
            have hne0_t : ¬ ((rest0.length : Int) + (tail.length : Int) + 1 = 0) := by omega
            have hlb_eq : (bs'.drop 4).take 2 = lbytes := by
              have hd : bs'.drop 4 = bs.drop 4 ++ tail := List.drop_append_of_le_length (by omega)
              rw [hd, List.take_append_of_le_length (by simp; omega)]
            by_cases hlt40_t : bs'.length < 40
            · have hlt40_t' : (rest0.length : Int) + (tail.length : Int) + 1 < 40 := by
                simp [bs', bs] at hlt40_t; omega
              have hge6_t : (6 : Int) ≤ (rest0.length : Int) + (tail.length : Int) + 1 := by omega
              have hmi0_t := matchInteger_byte_bin b0 (rest0 ++ tail)
              have hmt0_t := matchTail_aligned (rest0 ++ tail)
              let s4 := bs'.drop 4
              let r6 := s4.drop 2
              have heq_s4 : lbytes ++ r6 = s4 := by
                rw [← hlb_eq]; exact List.take_append_drop 2 s4
              have hmb4 : Lynx.Term.Bitstring.matchBinary (bin (b0 :: (rest0 ++ tail))) (.integer 4) 8 =
                  some (bin (bs'.take 4), bin s4) := matchBinary_prefix bs' 4 (by simp [bs']; omega)
              have hmi_pl : Lynx.Term.Bitstring.matchInteger (bin s4) (.integer 16) 1 Bool.false Bool.false =
                  some (.integer plen, bin r6) := by
                have h := Lynx.Term.Bitstring.matchInteger_bytes lbytes r6
                  (Lynx.Term.Bitstring.valid_aligned _) 16 (by omega)
                simpa only [bin, heq_s4] using h
              have hmt_r6 := matchTail_aligned r6
              have hbig' : (max : Int) < 40 + (plen : Int) := by omega
              change Elixir.Cordial.Wire.IPv6Frame.«take_raw/2» (bin (b0 :: (rest0 ++ tail))) (.integer max) = _
              simp [Elixir.Cordial.Wire.IPv6Frame.«take_raw/2»,
                Elixir.Cordial.Wire.IPv6Frame.«check_partial_header/3»,
                Elixir.Cordial.Wire.IPv6Frame.«check_partial_length/3»,
                Elixir.Cordial.Error.«new/2», errTerm,
                hge40, hne0_t, hlt40_t', hmi0_t, hmt0_t, Lynx.Term.Bitstring.extract,
                hv6', hge6_t, hmb4, hmi_pl, hmt_r6, hbig']
            · have hnot40_t : ¬ ((rest0.length : Int) + (tail.length : Int) + 1 < 40) := by
                simp [bs', bs] at hlt40_t; omega
              let hdr := bs'.take 40
              let r := bs'.drop 40
              have hhdr_len : hdr.length = 40 := by simp [hdr]; omega
              have hhdr_head : hdr.head (by intro h; simp [h] at hhdr_len) = b0 := by
                simp [hdr, bs', bs]
              have hhdr_lb : (hdr.drop 4).take 2 = lbytes := by
                rw [← hlb_eq]
                have h1 : (bs'.take 40).drop 4 = (bs'.drop 4).take 36 := List.drop_take
                rw [show hdr = bs'.take 40 from rfl, h1, List.take_take]
                rfl
              have hdec := decode_header_too_large hdr hhdr_len max hmax b0 hhdr_head hv6 plen
                (by rw [hhdr_lb]) hbig
              have hmb_hdr : Lynx.Term.Bitstring.matchBinary (bin (b0 :: (rest0 ++ tail))) (.integer 40) 8 =
                  some (bin hdr, bin r) := matchBinary_prefix bs' 40 (by omega)
              have hmt_r := matchTail_aligned r
              change Elixir.Cordial.Wire.IPv6Frame.«take_raw/2» (bin (b0 :: (rest0 ++ tail))) (.integer max) = _
              simp [Elixir.Cordial.Wire.IPv6Frame.«take_raw/2»,
                Elixir.Cordial.Wire.IPv6Frame.«take_complete_header/2»,
                hge40, hne0_t, hnot40_t, hmb_hdr, hmt_r, Lynx.Term.Bitstring.extract, hdec, errTerm]
          refine ⟨.atom "frame_too_large", ?_, hbig_any⟩
          simpa using hbig_any []
        · by_cases hlt40 : bs.length < 40
          · right; left
            have hlt40' : (rest0.length : Int) + 1 < 40 := by omega
            have hge6 : (6 : Int) ≤ (rest0.length : Int) + 1 := by omega
            have hmi0 := matchInteger_byte_bin b0 rest0
            have hmt0 := matchTail_aligned rest0
            let s4 := bs.drop 4
            let r6 := s4.drop 2
            have heq_s4 : lbytes ++ r6 = s4 := List.take_append_drop 2 s4
            have hmb4 : Lynx.Term.Bitstring.matchBinary (bin (b0 :: rest0)) (.integer 4) 8 =
                some (bin (bs.take 4), bin s4) := matchBinary_prefix bs 4 (by omega)
            have hmi_pl : Lynx.Term.Bitstring.matchInteger (bin s4) (.integer 16) 1 Bool.false Bool.false =
                some (.integer plen, bin r6) := by
              have h := Lynx.Term.Bitstring.matchInteger_bytes lbytes r6
                (Lynx.Term.Bitstring.valid_aligned _) 16 (by omega)
              simpa only [bin, heq_s4] using h
            have hmt_r6 := matchTail_aligned r6
            have hnb : ¬ ((max : Int) < 40 + (plen : Int)) := by omega
            refine ⟨by simp; omega, ?_⟩
            simp [Elixir.Cordial.Wire.IPv6Frame.«take_raw/2»,
              Elixir.Cordial.Wire.IPv6Frame.«check_partial_header/3»,
              Elixir.Cordial.Wire.IPv6Frame.«check_partial_length/3»,
              hge40, hne0_r0, hlt40', hmi0, hmt0, Lynx.Term.Bitstring.extract,
              hv6', hge6, hmb4, hmi_pl, hmt_r6, hnb]
          · have hnot40 : ¬ ((rest0.length : Int) + 1 < 40) := by omega
            let hdr := bs.take 40
            let r := bs.drop 40
            have hhdr_len : hdr.length = 40 := by simp [hdr]; omega
            have hr_len : r.length + 40 = bs.length := by simp [r]; omega
            have hhdr_head : hdr.head (by intro h; simp [h] at hhdr_len) = b0 := by
              simp [hdr, bs]
            have hhdr_lb : (hdr.drop 4).take 2 = lbytes := by
              have h1 : (bs.take 40).drop 4 = (bs.drop 4).take 36 := List.drop_take
              rw [show hdr = bs.take 40 from rfl, h1, List.take_take]
              rfl
            have hdec := decode_header_ok hdr hhdr_len max hmax b0 hhdr_head hv6 plen
              (by rw [hhdr_lb]) (by omega)
            have hmb_hdr : Lynx.Term.Bitstring.matchBinary (bin (b0 :: rest0)) (.integer 40) 8 =
                some (bin hdr, bin r) := matchBinary_prefix bs 40 (by omega)
            have hmt_r := matchTail_aligned r
            by_cases hshort : r.length < plen
            · right; left
              have hshort' : (r.length : Int) < (plen : Int) := by omega
              refine ⟨by simp; omega, ?_⟩
              simp [Elixir.Cordial.Wire.IPv6Frame.«take_raw/2»,
                Elixir.Cordial.Wire.IPv6Frame.«take_complete_header/2»,
                Elixir.Cordial.Wire.IPv6Frame.«take_packet/3»,
                hge40, hne0_r0, hnot40, hmb_hdr, hmt_r, Lynx.Term.Bitstring.extract,
                hdec, Lynx.Term.getMapKeys, hshort']
            · left
              have hle_tot : 40 + plen ≤ bs.length := by omega
              have hnot_short : ¬ (r.length : Int) < (plen : Int) := by omega
              let pkt := bs.take (40 + plen)
              let rem := bs.drop (40 + plen)
              have hmb_pkt : Lynx.Term.Bitstring.matchBinary (bin (b0 :: rest0)) (.integer (40 + plen)) 8 =
                  some (bin pkt, bin rem) := by
                simpa [show ((40 + plen : Nat) : Int) = 40 + (plen : Int) by omega] using
                  matchBinary_prefix bs (40 + plen) hle_tot
              have hmt_rem := matchTail_aligned rem
              refine ⟨pkt, rem, by simp [rem]; omega, ?_, ?_⟩
              · simp [Elixir.Cordial.Wire.IPv6Frame.«take_raw/2»,
                  Elixir.Cordial.Wire.IPv6Frame.«take_complete_header/2»,
                  Elixir.Cordial.Wire.IPv6Frame.«take_packet/3»,
                  hge40, hne0_r0, hnot40, hmb_hdr, hmt_r, Lynx.Term.Bitstring.extract,
                  hdec, Lynx.Term.getMapKeys, hnot_short, hmb_pkt, hmt_rem]
              · intro tail
                have hne0_t : ¬ ((rest0.length : Int) + (tail.length : Int) + 1 = 0) := by omega
                have hnot40_t : ¬ ((rest0.length : Int) + (tail.length : Int) + 1 < 40) := by omega
                have hmb_hdr_t : Lynx.Term.Bitstring.matchBinary (bin (b0 :: (rest0 ++ tail))) (.integer 40) 8 =
                    some (bin hdr, bin (r ++ tail)) := by
                  have h := matchBinary_prefix (bs ++ tail) 40 (by simp; omega)
                  rw [List.take_append_of_le_length (by omega),
                    List.drop_append_of_le_length (by omega)] at h
                  exact h
                have hmt_rt := matchTail_aligned (r ++ tail)
                have hnot_short_t : ¬ ((r.length : Int) + (tail.length : Int)) < (plen : Int) := by omega
                have hmb_pkt_t : Lynx.Term.Bitstring.matchBinary (bin (b0 :: (rest0 ++ tail))) (.integer (40 + plen)) 8 =
                    some (bin pkt, bin (rem ++ tail)) := by
                  have h := matchBinary_prefix (bs ++ tail) (40 + plen) (by simp; omega)
                  rw [List.take_append_of_le_length hle_tot,
                    List.drop_append_of_le_length hle_tot] at h
                  have hcast : ((40 + plen : Nat) : Int) = 40 + (plen : Int) := by omega
                  rw [hcast] at h
                  exact h
                have hmt_rem_t := matchTail_aligned (rem ++ tail)
                change Elixir.Cordial.Wire.IPv6Frame.«take_raw/2» (bin (b0 :: (rest0 ++ tail))) (.integer max) = _
                simp [Elixir.Cordial.Wire.IPv6Frame.«take_raw/2»,
                  Elixir.Cordial.Wire.IPv6Frame.«take_complete_header/2»,
                  Elixir.Cordial.Wire.IPv6Frame.«take_packet/3»,
                  hge40, hne0_t, hnot40_t, hmb_hdr_t, hmt_rt, Lynx.Term.Bitstring.extract,
                  hdec, Lynx.Term.getMapKeys, hnot_short_t, hmb_pkt_t, hmt_rem_t]

/-! ## `IPv6Frame.drain` and `IPv6Frame.feed` specifications -/

private theorem drain_spec (max : Nat) (hmax : 40 ≤ max) :
    ∀ n : Nat, ∀ bs : List UInt8, bs.length = n →
      (∃ (fs : List Lynx.Term) (rest : List UInt8),
        rest.length < max ∧
        ∀ acc : List Lynx.Term,
          Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin bs) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "ok", Lynx.Term.list (fs ++ acc), bin rest])) ∨
      (∃ (fs : List Lynx.Term) (detail : Lynx.Term),
        ∀ acc : List Lynx.Term,
          Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin bs) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "error", Lynx.Term.list (fs ++ acc), errObj detail])) := by
  intro n
  refine Nat.strongRecOn n fun n ih bs hlen => ?_
  rcases take_raw_spec bs max hmax with
    ⟨pkt, rest, hlt, hok, _⟩ | ⟨hbound, hmore⟩ | ⟨detail, herr, _⟩
  · have hlt' : rest.length < n := by omega
    rcases ih rest.length hlt' rest rfl with ⟨fs, rem, hrem_b, hrem⟩ | ⟨fs, detail, herr⟩
    · left
      refine ⟨fs ++ [bin pkt], rem, hrem_b, fun acc => ?_⟩
      rw [Elixir.Cordial.Wire.IPv6Frame.«drain/3»]
      simp only [hok, bind, Except.bind]
      change Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin rest) (.integer max)
          (Lynx.Term.list (bin pkt :: acc)) = _
      rw [hrem (bin pkt :: acc)]
      simp only [List.append_assoc, List.singleton_append]
    · right
      refine ⟨fs ++ [bin pkt], detail, fun acc => ?_⟩
      rw [Elixir.Cordial.Wire.IPv6Frame.«drain/3»]
      simp only [hok, bind, Except.bind]
      change Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin rest) (.integer max)
          (Lynx.Term.list (bin pkt :: acc)) = _
      rw [herr (bin pkt :: acc)]
      simp only [List.append_assoc, List.singleton_append]
  · left
    refine ⟨[], bs, hbound, fun acc => ?_⟩
    rw [Elixir.Cordial.Wire.IPv6Frame.«drain/3»]
    simp only [hmore, bind, Except.bind, pure, Except.pure, List.nil_append]
  · right
    refine ⟨[], detail, fun acc => ?_⟩
    rw [Elixir.Cordial.Wire.IPv6Frame.«drain/3»]
    simp only [herr, errTerm, bind, Except.bind, pure, Except.pure, List.nil_append]

private theorem drain_frag (max : Nat) (hmax : 40 ≤ max) (b : List UInt8) :
    ∀ n : Nat, ∀ a : List UInt8, a.length = n →
      ∀ acc : List Lynx.Term,
        (∃ (fs1 fs2 : List Lynx.Term) (r1 r2 : List UInt8),
          Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin a) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "ok", Lynx.Term.list (fs1 ++ acc), bin r1]) ∧
          Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin (r1 ++ b)) (.integer max) (Lynx.Term.list []) =
            .ok (.tuple #[.atom "ok", Lynx.Term.list fs2, bin r2]) ∧
          Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin (a ++ b)) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "ok", Lynx.Term.list (fs2 ++ fs1 ++ acc), bin r2])) ∨
        (∃ (fs1 fs2 : List Lynx.Term) (r1 : List UInt8) (detail : Lynx.Term),
          Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin a) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "ok", Lynx.Term.list (fs1 ++ acc), bin r1]) ∧
          Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin (r1 ++ b)) (.integer max) (Lynx.Term.list []) =
            .ok (.tuple #[.atom "error", Lynx.Term.list fs2, errObj detail]) ∧
          Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin (a ++ b)) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "error", Lynx.Term.list (fs2 ++ fs1 ++ acc), errObj detail])) ∨
        (∃ (fs1 : List Lynx.Term) (detail : Lynx.Term),
          Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin a) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "error", Lynx.Term.list (fs1 ++ acc), errObj detail]) ∧
          Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin (a ++ b)) (.integer max) (Lynx.Term.list acc) =
            .ok (.tuple #[.atom "error", Lynx.Term.list (fs1 ++ acc), errObj detail])) := by
  intro n
  refine Nat.strongRecOn n fun n ih a hlen acc => ?_
  rcases take_raw_spec a max hmax with
    ⟨pkt, rest, hlt, hok, hok_app⟩ | ⟨_, hmore⟩ | ⟨detail, herr, herr_app⟩
  · have hlt' : rest.length < n := by omega
    have hstep_a :
        Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin a) (.integer max) (Lynx.Term.list acc) =
        Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin rest) (.integer max) (Lynx.Term.list (bin pkt :: acc)) := by
      rw [Elixir.Cordial.Wire.IPv6Frame.«drain/3»]
      simp only [hok, bind, Except.bind]
    have hstep_ab :
        Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin (a ++ b)) (.integer max) (Lynx.Term.list acc) =
        Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin (rest ++ b)) (.integer max) (Lynx.Term.list (bin pkt :: acc)) := by
      rw [Elixir.Cordial.Wire.IPv6Frame.«drain/3»]
      simp only [hok_app b, bind, Except.bind]
    rcases ih rest.length hlt' rest rfl (bin pkt :: acc) with
      ⟨fs1, fs2, r1, r2, ha, hb, hab⟩ | ⟨fs1, fs2, r1, detail, ha, hb, hab⟩ | ⟨fs1, detail, ha, hab⟩
    · left
      refine ⟨fs1 ++ [bin pkt], fs2, r1, r2, ?_, hb, ?_⟩
      · rw [hstep_a, ha]; simp only [List.append_assoc, List.singleton_append]
      · rw [hstep_ab, hab]; simp only [List.append_assoc, List.singleton_append]
    · right; left
      refine ⟨fs1 ++ [bin pkt], fs2, r1, detail, ?_, hb, ?_⟩
      · rw [hstep_a, ha]; simp only [List.append_assoc, List.singleton_append]
      · rw [hstep_ab, hab]; simp only [List.append_assoc, List.singleton_append]
    · right; right
      refine ⟨fs1 ++ [bin pkt], detail, ?_, ?_⟩
      · rw [hstep_a, ha]; simp only [List.append_assoc, List.singleton_append]
      · rw [hstep_ab, hab]; simp only [List.append_assoc, List.singleton_append]
  · have ha_more :
        Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin a) (.integer max) (Lynx.Term.list acc) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list ([] ++ acc), bin a]) := by
      rw [Elixir.Cordial.Wire.IPv6Frame.«drain/3»]
      simp only [hmore, bind, Except.bind, pure, Except.pure, List.nil_append]
    rcases drain_spec max hmax (a ++ b).length (a ++ b) rfl with ⟨fs2, r2, _, hrem⟩ | ⟨fs2, detail, herr⟩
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
    · rw [Elixir.Cordial.Wire.IPv6Frame.«drain/3»]
      simp only [herr, errTerm, bind, Except.bind, pure, Except.pure, List.nil_append]
    · rw [Elixir.Cordial.Wire.IPv6Frame.«drain/3»]
      simp only [herr_app b, errTerm, bind, Except.bind, pure, Except.pure, List.nil_append]

private theorem feed_eq_drain (init chunk : List UInt8) (max : Nat) (hmax : 40 ≤ max) :
    Elixir.Cordial.Wire.IPv6Frame.«feed/3» (bin init) (bin chunk) (.integer max) =
      (do
        let res ← Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin (init ++ chunk)) (.integer max) Lynx.Term.nil
        match res with
        | .tuple ⟨[.atom "ok", rev, rest]⟩ => do
          let pkts ← Erlang.lists.«reverse/1» rev
          pure (.tuple #[.atom "ok", pkts, rest])
        | .tuple ⟨[.atom "error", rev, err]⟩ => do
          let pkts ← Erlang.lists.«reverse/1» rev
          pure (.tuple #[.atom "error", pkts, err])
        | other => Except.error (.error (.tuple #[.atom "case_clause", other]))) := by
  have hge40 : (40 : Int) ≤ (max : Int) := by omega
  have hcat :
      (Except.bind (Lynx.Term.Bitstring.binarySegment (bin init) (.atom "all") 8)
        (fun s => Except.bind (Lynx.Term.Bitstring.binarySegment (bin chunk) (.atom "all") 8)
          (fun t => Lynx.Term.Bitstring.append s t))) = .ok (bin (init ++ chunk)) := by
    simp only [bin, Lynx.Term.Bitstring.binarySegment_aligned, Except.bind,
      Lynx.Term.Bitstring.append_bytes]
  simp only [Elixir.Cordial.Wire.IPv6Frame.«feed/3», is_binary_bin,
    Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2_integers», hge40, ↓reduceIte,
    Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.tryWith, Lynx.Term.true]
  simp only [hcat]
  rfl

/-! ## Top-level Lynx law theorems -/

theorem ipv6_frame_roundtrip (first_byte tc_fl tail_hdr payload trailing max_frame_size : Lynx.Term)
    (requires :
      Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_frame_roundtrip:requires/6»
        first_byte tc_fl tail_hdr payload trailing max_frame_size = .ok Lynx.Term.true) :
    Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_frame_roundtrip:ensures/6»
        first_byte tc_fl tail_hdr payload trailing max_frame_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_frame_roundtrip:requires/6»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfint, hf96⟩, hf111⟩, htcbin⟩, htclen⟩, hthbin⟩, hthlen⟩, hpbin⟩, hplen⟩, htrbin⟩, hmaxint⟩, hmaxge⟩
  cases first_byte <;> simp [Erlang.erlang.«is_integer/1»] at hfint
  rename_i fb
  cases tc_fl <;> simp [Erlang.erlang.«is_binary/1»] at htcbin
  rename_i tcbytes tctrail tcvalid
  have htct0 : tctrail = 0 := by
    rcases tctrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at htcbin
  subst htct0
  cases tail_hdr <;> simp [Erlang.erlang.«is_binary/1»] at hthbin
  rename_i thbytes thtrail thvalid
  have htht0 : thtrail = 0 := by
    rcases thtrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hthbin
  subst htht0
  cases payload <;> simp [Erlang.erlang.«is_binary/1»] at hpbin
  rename_i pbytes ptrail pvalid
  have hptr0 : ptrail = 0 := by
    rcases ptrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hpbin
  subst hptr0
  cases trailing <;> simp [Erlang.erlang.«is_binary/1»] at htrbin
  rename_i trbytes trtrail trvalid
  have htrt0 : trtrail = 0 := by
    rcases trtrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at htrbin
  subst htrt0
  cases max_frame_size <;> simp [Erlang.erlang.«is_integer/1»] at hmaxint
  rename_i m
  simp at hf96 hf111
  obtain ⟨fbn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ fb)
  rcases tcbytes with ⟨⟨tcbs⟩⟩
  rcases thbytes with ⟨⟨thbs⟩⟩
  rcases pbytes with ⟨⟨pbs⟩⟩
  rcases trbytes with ⟨⟨trbs⟩⟩
  simp [Erlang.erlang.«byte_size/1», ByteArray.size] at htclen hthlen hplen hmaxge
  obtain ⟨mn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  have htc3 : tcbs.length = 3 := by omega
  have hth34 : thbs.length = 34 := by omega
  have hp_lt : pbs.length < 65536 := by omega
  have hmax40 : 40 ≤ mn := by omega
  let hdr := u8Bytes fbn ++ (tcbs ++ (u16Bytes pbs.length ++ thbs))
  let pkt := hdr ++ pbs
  have hhdr_len : hdr.length = 40 := by simp [hdr, u8Bytes, u16Bytes, htc3, hth34]
  have hhdr_head : hdr.head (by intro h; simp [h] at hhdr_len) = UInt8.ofNat (fbn % 256) := by
    simp [hdr, u8Bytes]
  have hfb_div : (UInt8.ofNat (fbn % 256)).toNat / 16 = 6 := by
    rw [ui8_ofNat_toNat (fbn % 256) (Nat.mod_lt _ (by decide))]; omega
  have hhdr_lb : (hdr.drop 4).take 2 = u16Bytes pbs.length := by
    have hd : hdr.drop 4 = u16Bytes pbs.length ++ thbs := by
      have : hdr = (u8Bytes fbn ++ tcbs) ++ (u16Bytes pbs.length ++ thbs) := by
        simp [hdr, List.append_assoc]
      rw [this, List.drop_append_of_le_length (by simp [u8Bytes, htc3])]
      simp [u8Bytes, htc3]
    rw [hd, List.take_append_of_le_length (by simp [u16Bytes])]
    simp [u16Bytes]
  have hdec_hdr :
      Elixir.Cordial.Wire.IPv6Frame.«decode_header/2» (bin hdr) (.integer mn) =
        .ok (.tuple #[.atom "ok", .map [
          (.atom "payload_length", .integer pbs.length),
          (.atom "total_length", .integer (40 + pbs.length))]]) :=
    decode_header_ok hdr hhdr_len mn hmax40 (UInt8.ofNat (fbn % 256)) hhdr_head hfb_div pbs.length
      (by rw [hhdr_lb, u16Bytes_foldl pbs.length hp_lt]) (by omega)
  have hdec_body :
      Elixir.Cordial.Wire.IPv6Frame.«decode_body/2»
        (.map [(.atom "payload_length", .integer pbs.length),
               (.atom "total_length", .integer (40 + pbs.length))]) (bin pbs) =
        .ok (.tuple #[.atom "ok", bin pbs]) := by
    have h0 : (0 : Int) ≤ (pbs.length : Int) := by omega
    have hle : (pbs.length : Int) ≤ 65535 := by omega
    simp [Elixir.Cordial.Wire.IPv6Frame.«decode_body/2», Lynx.Term.getMapKeys, h0, hle]
  have htake_any : ∀ tail : List UInt8,
      Elixir.Cordial.Wire.IPv6Frame.«take_raw/2» (bin (pkt ++ tail)) (.integer mn) =
        .ok (.tuple #[.atom "ok", bin pkt, bin tail]) := by
    intro tail
    have hge40 : (40 : Int) ≤ (mn : Int) := by omega
    have hpkt_len : pkt.length = 40 + pbs.length := by simp [pkt, hhdr_len]
    have hne0 : ¬ ((40 : Int) + (pbs.length : Int) + (tail.length : Int) = 0) := by omega
    have hnot40 : ¬ ((40 : Int) + (pbs.length : Int) + (tail.length : Int) < 40) := by omega
    have hmb_hdr : Lynx.Term.Bitstring.matchBinary (bin (pkt ++ tail)) (.integer 40) 8 =
        some (bin hdr, bin (pbs ++ tail)) := by
      have h := matchBinary_prefix (pkt ++ tail) 40 (by simp [hpkt_len]; omega)
      have h1 : pkt ++ tail = hdr ++ (pbs ++ tail) := by simp [pkt, List.append_assoc]
      rw [h1, List.take_append_of_le_length (by omega),
        List.take_of_length_le (show hdr.length ≤ 40 by omega),
        List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
        List.nil_append] at h
      simpa [h1] using h
    have hmt_r := matchTail_aligned (pbs ++ tail)
    have hnot_short : ¬ ((pbs.length : Int) + (tail.length : Int) < (pbs.length : Int)) := by omega
    have hmb_pkt : Lynx.Term.Bitstring.matchBinary (bin (pkt ++ tail)) (.integer (40 + pbs.length)) 8 =
        some (bin pkt, bin tail) := by
      have h := matchBinary_prefix (pkt ++ tail) (40 + pbs.length) (by simp [hpkt_len])
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
        List.nil_append] at h
      simpa [Int.natCast_add] using h
    have hmt_t := matchTail_aligned tail
    have hkeys :
        Lynx.Term.getMapKeys [.atom "payload_length", .atom "total_length"]
          (.map [(.atom "payload_length", .integer pbs.length),
                 (.atom "total_length", .integer (40 + (pbs.length : Int)))]) =
          [.integer pbs.length, .integer (40 + (pbs.length : Int))] := by
      simp [Lynx.Term.getMapKeys]
    simp only [Elixir.Cordial.Wire.IPv6Frame.«take_raw/2»,
      Elixir.Cordial.Wire.IPv6Frame.«take_complete_header/2»,
      Elixir.Cordial.Wire.IPv6Frame.«take_packet/3»,
      is_binary_bin, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2_integers»,
      hge40, ↓reduceIte, Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.tryWith,
      Lynx.Term.true, Lynx.Term.false, byte_size_bin, List.length_append, hpkt_len, Int.natCast_add,
      show ((40 : Nat) : Int) = 40 from rfl,
      Erlang.erlang.«==/2_integers», Erlang.erlang.«</2_integers»,
      hne0, hnot40, hnot_short, hmb_hdr, hmt_r, Lynx.Term.Bitstring.extract,
      hdec_hdr, hkeys, hmb_pkt, hmt_t, bind, Except.bind, pure, Except.pure]
  have htake_nil := htake_any []
  rw [List.append_nil] at htake_nil
  have hdec_raw :
      Elixir.Cordial.Wire.IPv6Frame.«decode_raw/2» (bin pkt) (.integer mn) =
        .ok (.tuple #[.atom "ok", bin pkt]) := by
    have hge40 : (40 : Int) ≤ (mn : Int) := by omega
    simp [Elixir.Cordial.Wire.IPv6Frame.«decode_raw/2», hge40, htake_nil]
    rfl
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_frame_roundtrip:ensures/6»,
    show (Lynx.Term.bitstring ⟨tcbs.toArray⟩ 0 tcvalid) = bin tcbs from rfl,
    show (Lynx.Term.bitstring ⟨thbs.toArray⟩ 0 thvalid) = bin thbs from rfl,
    show (Lynx.Term.bitstring ⟨pbs.toArray⟩ 0 pvalid) = bin pbs from rfl,
    show (Lynx.Term.bitstring ⟨trbs.toArray⟩ 0 trvalid) = bin trbs from rfl,
    integerSegment_u8_big, integerSegment_u16_big, binarySegment_bin, append_bin, Except.bind,
    show u8Bytes fbn ++ (tcbs ++ (u16Bytes pbs.length ++ thbs)) = hdr from rfl,
    show hdr ++ pbs = pkt from rfl,
    hdec_hdr, Lynx.Term.getMapKeys, hdec_body, hdec_raw, htake_any trbs,
    Erlang.erlang.«=:=/2_self»]

theorem ipv6_frame_rejects_bad_version (first_byte rest_hdr max_frame_size : Lynx.Term)
    (requires :
      Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_frame_rejects_bad_version:requires/3»
        first_byte rest_hdr max_frame_size = .ok Lynx.Term.true) :
    Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_frame_rejects_bad_version:ensures/3»
        first_byte rest_hdr max_frame_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_frame_rejects_bad_version:requires/3»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨hfint, hf0⟩, hf255⟩, hdiv_ne⟩, hrbin⟩, hrlen⟩, hmaxint⟩, hmax40⟩
  cases first_byte <;> simp [Erlang.erlang.«is_integer/1»] at hfint
  rename_i fb
  cases rest_hdr <;> simp [Erlang.erlang.«is_binary/1»] at hrbin
  rename_i rbytes rtrail rvalid
  have hrtr0 : rtrail = 0 := by
    rcases rtrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hrbin
  subst hrtr0
  cases max_frame_size <;> simp [Erlang.erlang.«is_integer/1»] at hmaxint
  rename_i m
  simp at hf0 hf255 hmax40
  obtain ⟨fbn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨mn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  rcases rbytes with ⟨⟨rbs⟩⟩
  simp [Erlang.erlang.«byte_size/1», ByteArray.size] at hrlen
  have hr39 : rbs.length = 39 := by omega
  have hdiv_fb := erlang_div16 fbn
  rw [hdiv_fb] at hdiv_ne
  simp [Erlang.erlang.«=/=/2»] at hdiv_ne
  have hne6 : fbn / 16 ≠ 6 := by omega
  let hdr := u8Bytes fbn ++ rbs
  have hhdr_len : hdr.length = 40 := by simp [hdr, u8Bytes, hr39]
  have hhdr_head : hdr.head (by intro h; simp [h] at hhdr_len) = UInt8.ofNat (fbn % 256) := by
    simp [hdr, u8Bytes]
  have hfb_toNat : (UInt8.ofNat (fbn % 256)).toNat = fbn := by
    rw [ui8_ofNat_toNat (fbn % 256) (Nat.mod_lt _ (by decide))]
    exact Nat.mod_eq_of_lt (by omega)
  have hdec := decode_header_bad_version hdr hhdr_len mn (by omega) (UInt8.ofNat (fbn % 256))
    hhdr_head (by rw [hfb_toNat]; exact hne6)
  rw [hfb_toNat] at hdec
  have hge40 : (40 : Int) ≤ (mn : Int) := by omega
  have hmb : Lynx.Term.Bitstring.matchBinary (bin hdr) (.integer 40) 8 =
      some (bin hdr, bin []) := by
    have h := matchBinary_prefix hdr 40 (by omega)
    rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega)] at h
    exact h
  have hmt := matchTail_aligned []
  have htake :
      Elixir.Cordial.Wire.IPv6Frame.«take_raw/2» (bin hdr) (.integer mn) =
        .ok (errTerm (.tuple #[.atom "unexpected_ip_version", .integer (fbn / 16)])) := by
    simp only [Elixir.Cordial.Wire.IPv6Frame.«take_raw/2»,
      Elixir.Cordial.Wire.IPv6Frame.«take_complete_header/2»,
      is_binary_bin, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2_integers»,
      hge40, ↓reduceIte, Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.tryWith,
      Lynx.Term.true, Lynx.Term.false, byte_size_bin, hhdr_len,
      show ((40 : Nat) : Int) = 40 from rfl,
      Erlang.erlang.«==/2_integers», Erlang.erlang.«</2_integers»,
      show ¬ ((40 : Int) = 0) by omega, show ¬ ((40 : Int) < 40) by omega,
      hmb, hmt, Lynx.Term.Bitstring.extract, hdec, errTerm, bind, Except.bind, pure, Except.pure]
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_frame_rejects_bad_version:ensures/3»,
    show (Lynx.Term.bitstring ⟨rbs.toArray⟩ 0 rvalid) = bin rbs from rfl,
    Elixir.Cordial.Error.«new/2», integerSegment_u8_big, binarySegment_bin, append_bin,
    Except.bind, show u8Bytes fbn ++ rbs = hdr from rfl, hdec, htake, errTerm,
    Erlang.erlang.«=:=/2_self»]

theorem ipv6_frame_rejects_oversized (first_byte tc_fl payload_len tail_hdr max_frame_size : Lynx.Term)
    (requires :
      Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_frame_rejects_oversized:requires/5»
        first_byte tc_fl payload_len tail_hdr max_frame_size = .ok Lynx.Term.true) :
    Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_frame_rejects_oversized:ensures/5»
        first_byte tc_fl payload_len tail_hdr max_frame_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_frame_rejects_oversized:requires/5»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfint, hf96⟩, hf111⟩, htcbin⟩, htclen⟩, hplint⟩, hpl0⟩, hplmax⟩, hthbin⟩, hthlen⟩, hmaxint⟩, hmax40⟩, hbig⟩
  cases first_byte <;> simp [Erlang.erlang.«is_integer/1»] at hfint
  rename_i fb
  cases tc_fl <;> simp [Erlang.erlang.«is_binary/1»] at htcbin
  rename_i tcbytes tctrail tcvalid
  have htct0 : tctrail = 0 := by
    rcases tctrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at htcbin
  subst htct0
  cases payload_len <;> simp [Erlang.erlang.«is_integer/1»] at hplint
  rename_i pl
  cases tail_hdr <;> simp [Erlang.erlang.«is_binary/1»] at hthbin
  rename_i thbytes thtrail thvalid
  have htht0 : thtrail = 0 := by
    rcases thtrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hthbin
  subst htht0
  cases max_frame_size <;> simp [Erlang.erlang.«is_integer/1»] at hmaxint
  rename_i m
  simp at hf96 hf111 hpl0 hplmax hmax40 hbig
  obtain ⟨fbn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ fb)
  obtain ⟨pln, rfl⟩ := Int.eq_ofNat_of_zero_le hpl0
  obtain ⟨mn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  rcases tcbytes with ⟨⟨tcbs⟩⟩
  rcases thbytes with ⟨⟨thbs⟩⟩
  simp [Erlang.erlang.«byte_size/1», ByteArray.size] at htclen hthlen
  have htc3 : tcbs.length = 3 := by omega
  have hth34 : thbs.length = 34 := by omega
  let hdr := u8Bytes fbn ++ (tcbs ++ (u16Bytes pln ++ thbs))
  have hhdr_len : hdr.length = 40 := by simp [hdr, u8Bytes, u16Bytes, htc3, hth34]
  have hhdr_head : hdr.head (by intro h; simp [h] at hhdr_len) = UInt8.ofNat (fbn % 256) := by
    simp [hdr, u8Bytes]
  have hfb_div : (UInt8.ofNat (fbn % 256)).toNat / 16 = 6 := by
    rw [ui8_ofNat_toNat (fbn % 256) (Nat.mod_lt _ (by decide))]; omega
  have hhdr_lb : (hdr.drop 4).take 2 = u16Bytes pln := by
    have hd : hdr.drop 4 = u16Bytes pln ++ thbs := by
      have : hdr = (u8Bytes fbn ++ tcbs) ++ (u16Bytes pln ++ thbs) := by
        simp [hdr, List.append_assoc]
      rw [this, List.drop_append_of_le_length (by simp [u8Bytes, htc3])]
      simp [u8Bytes, htc3]
    rw [hd, List.take_append_of_le_length (by simp [u16Bytes])]
    simp [u16Bytes]
  have hdec := decode_header_too_large hdr hhdr_len mn (by omega) (UInt8.ofNat (fbn % 256))
    hhdr_head hfb_div pln (by rw [hhdr_lb, u16Bytes_foldl pln (by omega)]) (by omega)
  have hge40 : (40 : Int) ≤ (mn : Int) := by omega
  have hmb : Lynx.Term.Bitstring.matchBinary (bin hdr) (.integer 40) 8 =
      some (bin hdr, bin []) := by
    have h := matchBinary_prefix hdr 40 (by omega)
    rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega)] at h
    exact h
  have hmt := matchTail_aligned []
  have htake :
      Elixir.Cordial.Wire.IPv6Frame.«take_raw/2» (bin hdr) (.integer mn) =
        .ok (errTerm (.atom "frame_too_large")) := by
    simp only [Elixir.Cordial.Wire.IPv6Frame.«take_raw/2»,
      Elixir.Cordial.Wire.IPv6Frame.«take_complete_header/2»,
      is_binary_bin, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2_integers»,
      hge40, ↓reduceIte, Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.tryWith,
      Lynx.Term.true, Lynx.Term.false, byte_size_bin, hhdr_len,
      show ((40 : Nat) : Int) = 40 from rfl,
      Erlang.erlang.«==/2_integers», Erlang.erlang.«</2_integers»,
      show ¬ ((40 : Int) = 0) by omega, show ¬ ((40 : Int) < 40) by omega,
      hmb, hmt, Lynx.Term.Bitstring.extract, hdec, errTerm, bind, Except.bind, pure, Except.pure]
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_frame_rejects_oversized:ensures/5»,
    show (Lynx.Term.bitstring ⟨tcbs.toArray⟩ 0 tcvalid) = bin tcbs from rfl,
    show (Lynx.Term.bitstring ⟨thbs.toArray⟩ 0 thvalid) = bin thbs from rfl,
    integerSegment_u8_big, integerSegment_u16_big, binarySegment_bin, append_bin, Except.bind,
    Elixir.Cordial.Error.«new/2»,
    show u8Bytes fbn ++ (tcbs ++ (u16Bytes pln ++ thbs)) = hdr from rfl,
    hdec, htake, errTerm, Erlang.erlang.«=:=/2_self»]

theorem ipv6_feed_total_and_bounded (initial chunk max_frame_size : Lynx.Term)
    (requires :
      Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_feed_total_and_bounded:requires/3»
        initial chunk max_frame_size = .ok Lynx.Term.true) :
    Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_feed_total_and_bounded:ensures/3»
        initial chunk max_frame_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_feed_total_and_bounded:requires/3»] at requires
  rcases requires with ⟨⟨⟨hibin, hcbin⟩, hmaxint⟩, hmax40⟩
  cases initial <;> simp [Erlang.erlang.«is_binary/1»] at hibin
  rename_i ibytes itrail ivalid
  have hit0 : itrail = 0 := by
    rcases itrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hibin
  subst hit0
  cases chunk <;> simp [Erlang.erlang.«is_binary/1»] at hcbin
  rename_i cbytes ctrail cvalid
  have hct0 : ctrail = 0 := by
    rcases ctrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hcbin
  subst hct0
  cases max_frame_size <;> simp [Erlang.erlang.«is_integer/1»] at hmaxint
  rename_i m
  simp at hmax40
  obtain ⟨mn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  rcases ibytes with ⟨⟨ibs⟩⟩
  rcases cbytes with ⟨⟨cbs⟩⟩
  have hfeed := feed_eq_drain ibs cbs mn (by omega)
  rcases drain_spec mn (by omega) (ibs ++ cbs).length (ibs ++ cbs) rfl with
    ⟨fs, rest, hbound, hrem⟩ | ⟨fs, detail, herr⟩
  · have hdrain : Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin (ibs ++ cbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", Lynx.Term.list fs, bin rest]) := by simpa using hrem []
    have hfeed_ok :
        Elixir.Cordial.Wire.IPv6Frame.«feed/3» (bin ibs) (bin cbs) (.integer mn) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list fs.reverse, bin rest]) := by
      rw [hfeed, hdrain]; simp [reverse1_list]
    have hbound' : (rest.length : Int) < (mn : Int) := by omega
    simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_feed_total_and_bounded:ensures/3»,
      show (Lynx.Term.bitstring ⟨ibs.toArray⟩ 0 ivalid) = bin ibs from rfl,
      show (Lynx.Term.bitstring ⟨cbs.toArray⟩ 0 cvalid) = bin cbs from rfl,
      hfeed_ok, hbound']
  · have hdrain : Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin (ibs ++ cbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list fs, errObj detail]) := by simpa using herr []
    have hfeed_err :
        Elixir.Cordial.Wire.IPv6Frame.«feed/3» (bin ibs) (bin cbs) (.integer mn) =
          .ok (.tuple #[.atom "error", Lynx.Term.list fs.reverse, errObj detail]) := by
      rw [hfeed, hdrain]; simp [reverse1_list]
    simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_feed_total_and_bounded:ensures/3»,
      show (Lynx.Term.bitstring ⟨ibs.toArray⟩ 0 ivalid) = bin ibs from rfl,
      show (Lynx.Term.bitstring ⟨cbs.toArray⟩ 0 cvalid) = bin cbs from rfl,
      hfeed_err, errObj, Lynx.Term.getMapKeys]

theorem ipv6_feed_fragmentation_invariance (initial a b max_frame_size : Lynx.Term)
    (requires :
      Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_feed_fragmentation_invariance:requires/4»
        initial a b max_frame_size = .ok Lynx.Term.true) :
    Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_feed_fragmentation_invariance:ensures/4»
        initial a b max_frame_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_feed_fragmentation_invariance:requires/4»] at requires
  rcases requires with ⟨⟨⟨⟨hibin, habin⟩, hbbin⟩, hmaxint⟩, hmax40⟩
  cases initial <;> simp [Erlang.erlang.«is_binary/1»] at hibin
  rename_i ibytes itrail ivalid
  have hit0 : itrail = 0 := by
    rcases itrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hibin
  subst hit0
  cases a <;> simp [Erlang.erlang.«is_binary/1»] at habin
  rename_i abytes atrail avalid
  have hat0 : atrail = 0 := by
    rcases atrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at habin
  subst hat0
  cases b <;> simp [Erlang.erlang.«is_binary/1»] at hbbin
  rename_i bbytes btrail bvalid
  have hbt0 : btrail = 0 := by
    rcases btrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hbbin
  subst hbt0
  cases max_frame_size <;> simp [Erlang.erlang.«is_integer/1»] at hmaxint
  rename_i m
  simp at hmax40
  obtain ⟨mn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  rcases ibytes with ⟨⟨ibs⟩⟩
  rcases abytes with ⟨⟨abs⟩⟩
  rcases bbytes with ⟨⟨bbs⟩⟩
  have hfeed_comb := feed_eq_drain ibs (abs ++ bbs) mn (by omega)
  have hfeed_a := feed_eq_drain ibs abs mn (by omega)
  have hassoc : ibs ++ (abs ++ bbs) = (ibs ++ abs) ++ bbs := (List.append_assoc ibs abs bbs).symm
  rw [hassoc] at hfeed_comb
  rcases drain_frag mn (by omega) bbs (ibs ++ abs).length (ibs ++ abs) rfl [] with
    ⟨fs1, fs2, r1, r2, ha, hb, hab⟩ | ⟨fs1, fs2, r1, detail, ha, hb, hab⟩ | ⟨fs1, detail, ha, hab⟩
  · have ha' : Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin (ibs ++ abs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", Lynx.Term.list fs1, bin r1]) := by simpa using ha
    have hb' : Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin (r1 ++ bbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", Lynx.Term.list fs2, bin r2]) := by simpa using hb
    have hab' : Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin ((ibs ++ abs) ++ bbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", Lynx.Term.list (fs2 ++ fs1), bin r2]) := by simpa using hab
    have hf_comb :
        Elixir.Cordial.Wire.IPv6Frame.«feed/3» (bin ibs) (bin (abs ++ bbs)) (.integer mn) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list (fs2 ++ fs1).reverse, bin r2]) := by
      rw [hfeed_comb, hab']; simp [reverse1_list]
    have hf_a :
        Elixir.Cordial.Wire.IPv6Frame.«feed/3» (bin ibs) (bin abs) (.integer mn) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list fs1.reverse, bin r1]) := by
      rw [hfeed_a, ha']; simp [reverse1_list]
    have hf_b :
        Elixir.Cordial.Wire.IPv6Frame.«feed/3» (bin r1) (bin bbs) (.integer mn) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list fs2.reverse, bin r2]) := by
      rw [feed_eq_drain r1 bbs mn (by omega), hb']; simp [reverse1_list]
    simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_feed_fragmentation_invariance:ensures/4»,
      show (Lynx.Term.bitstring ⟨ibs.toArray⟩ 0 ivalid) = bin ibs from rfl,
      show (Lynx.Term.bitstring ⟨abs.toArray⟩ 0 avalid) = bin abs from rfl,
      show (Lynx.Term.bitstring ⟨bbs.toArray⟩ 0 bvalid) = bin bbs from rfl,
      binarySegment_bin, append_bin, Except.bind, hf_comb, hf_a, hf_b,
      Erlang.erlang.«++/2_lists», List.reverse_append, Erlang.erlang.«=:=/2_self»]
  · have ha' : Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin (ibs ++ abs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", Lynx.Term.list fs1, bin r1]) := by simpa using ha
    have hb' : Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin (r1 ++ bbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list fs2, errObj detail]) := by simpa using hb
    have hab' : Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin ((ibs ++ abs) ++ bbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list (fs2 ++ fs1), errObj detail]) := by simpa using hab
    have hf_comb :
        Elixir.Cordial.Wire.IPv6Frame.«feed/3» (bin ibs) (bin (abs ++ bbs)) (.integer mn) =
          .ok (.tuple #[.atom "error", Lynx.Term.list (fs2 ++ fs1).reverse, errObj detail]) := by
      rw [hfeed_comb, hab']; simp [reverse1_list]
    have hf_a :
        Elixir.Cordial.Wire.IPv6Frame.«feed/3» (bin ibs) (bin abs) (.integer mn) =
          .ok (.tuple #[.atom "ok", Lynx.Term.list fs1.reverse, bin r1]) := by
      rw [hfeed_a, ha']; simp [reverse1_list]
    have hf_b :
        Elixir.Cordial.Wire.IPv6Frame.«feed/3» (bin r1) (bin bbs) (.integer mn) =
          .ok (.tuple #[.atom "error", Lynx.Term.list fs2.reverse, errObj detail]) := by
      rw [feed_eq_drain r1 bbs mn (by omega), hb']; simp [reverse1_list]
    simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_feed_fragmentation_invariance:ensures/4»,
      show (Lynx.Term.bitstring ⟨ibs.toArray⟩ 0 ivalid) = bin ibs from rfl,
      show (Lynx.Term.bitstring ⟨abs.toArray⟩ 0 avalid) = bin abs from rfl,
      show (Lynx.Term.bitstring ⟨bbs.toArray⟩ 0 bvalid) = bin bbs from rfl,
      binarySegment_bin, append_bin, Except.bind, hf_comb, hf_a, hf_b,
      Erlang.erlang.«++/2_lists», List.reverse_append, Erlang.erlang.«=:=/2_self»]
  · have ha' : Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin (ibs ++ abs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list fs1, errObj detail]) := by simpa using ha
    have hab' : Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin ((ibs ++ abs) ++ bbs)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list fs1, errObj detail]) := by simpa using hab
    have hf_comb :
        Elixir.Cordial.Wire.IPv6Frame.«feed/3» (bin ibs) (bin (abs ++ bbs)) (.integer mn) =
          .ok (.tuple #[.atom "error", Lynx.Term.list fs1.reverse, errObj detail]) := by
      rw [hfeed_comb, hab']; simp [reverse1_list]
    have hf_a :
        Elixir.Cordial.Wire.IPv6Frame.«feed/3» (bin ibs) (bin abs) (.integer mn) =
          .ok (.tuple #[.atom "error", Lynx.Term.list fs1.reverse, errObj detail]) := by
      rw [hfeed_a, ha']; simp [reverse1_list]
    simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_feed_fragmentation_invariance:ensures/4»,
      show (Lynx.Term.bitstring ⟨ibs.toArray⟩ 0 ivalid) = bin ibs from rfl,
      show (Lynx.Term.bitstring ⟨abs.toArray⟩ 0 avalid) = bin abs from rfl,
      show (Lynx.Term.bitstring ⟨bbs.toArray⟩ 0 bvalid) = bin bbs from rfl,
      binarySegment_bin, append_bin, Except.bind, hf_comb, hf_a,
      Erlang.erlang.«=:=/2_self»]

theorem ipv6_feed_preserves_valid_prefix
    (first_byte tc_fl tail_hdr payload bad_first_byte bad_tail max_frame_size : Lynx.Term)
    (requires :
      Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_feed_preserves_valid_prefix:requires/7»
        first_byte tc_fl tail_hdr payload bad_first_byte bad_tail max_frame_size = .ok Lynx.Term.true) :
    Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_feed_preserves_valid_prefix:ensures/7»
        first_byte tc_fl tail_hdr payload bad_first_byte bad_tail max_frame_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_feed_preserves_valid_prefix:requires/7»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfint, hf96⟩, hf111⟩, htcbin⟩, htclen⟩, hthbin⟩, hthlen⟩, hpbin⟩, hplen⟩, hbfint⟩, hbf0⟩, hbf255⟩, hbdiv_ne⟩, hbtbin⟩, hmaxint⟩, hmaxge⟩
  cases first_byte <;> simp [Erlang.erlang.«is_integer/1»] at hfint
  rename_i fb
  cases tc_fl <;> simp [Erlang.erlang.«is_binary/1»] at htcbin
  rename_i tcbytes tctrail tcvalid
  have htct0 : tctrail = 0 := by
    rcases tctrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at htcbin
  subst htct0
  cases tail_hdr <;> simp [Erlang.erlang.«is_binary/1»] at hthbin
  rename_i thbytes thtrail thvalid
  have htht0 : thtrail = 0 := by
    rcases thtrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hthbin
  subst htht0
  cases payload <;> simp [Erlang.erlang.«is_binary/1»] at hpbin
  rename_i pbytes ptrail pvalid
  have hptr0 : ptrail = 0 := by
    rcases ptrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hpbin
  subst hptr0
  cases bad_first_byte <;> simp [Erlang.erlang.«is_integer/1»] at hbfint
  rename_i bfb
  cases bad_tail <;> simp [Erlang.erlang.«is_binary/1»] at hbtbin
  rename_i btbytes bttrail btvalid
  have hbtt0 : bttrail = 0 := by
    rcases bttrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hbtbin
  subst hbtt0
  cases max_frame_size <;> simp [Erlang.erlang.«is_integer/1»] at hmaxint
  rename_i m
  simp at hf96 hf111 hbf0 hbf255
  obtain ⟨fbn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ fb)
  obtain ⟨bfbn, rfl⟩ := Int.eq_ofNat_of_zero_le hbf0
  rcases tcbytes with ⟨⟨tcbs⟩⟩
  rcases thbytes with ⟨⟨thbs⟩⟩
  rcases pbytes with ⟨⟨pbs⟩⟩
  rcases btbytes with ⟨⟨btbs⟩⟩
  simp [Erlang.erlang.«byte_size/1», ByteArray.size] at htclen hthlen hplen hmaxge
  obtain ⟨mn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  have htc3 : tcbs.length = 3 := by omega
  have hth34 : thbs.length = 34 := by omega
  have hp_lt : pbs.length < 65536 := by omega
  have hmax40 : 40 ≤ mn := by omega
  have hbdiv := erlang_div16 bfbn
  rw [hbdiv] at hbdiv_ne
  simp [Erlang.erlang.«=/=/2»] at hbdiv_ne
  have hbne6 : bfbn / 16 ≠ 6 := by omega
  let hdr := u8Bytes fbn ++ (tcbs ++ (u16Bytes pbs.length ++ thbs))
  let pkt := u8Bytes fbn ++ (tcbs ++ (u16Bytes pbs.length ++ (thbs ++ pbs)))
  have hpkt_eq : pkt = hdr ++ pbs := by simp [pkt, hdr, List.append_assoc]
  have hhdr_len : hdr.length = 40 := by simp [hdr, u8Bytes, u16Bytes, htc3, hth34]
  have hpkt_len : pkt.length = 40 + pbs.length := by rw [hpkt_eq]; simp [hhdr_len]
  let bad := u8Bytes bfbn ++ btbs
  have hhdr_head : hdr.head (by intro h; simp [h] at hhdr_len) = UInt8.ofNat (fbn % 256) := by
    simp [hdr, u8Bytes]
  have hfb_div : (UInt8.ofNat (fbn % 256)).toNat / 16 = 6 := by
    rw [ui8_ofNat_toNat (fbn % 256) (Nat.mod_lt _ (by decide))]; omega
  have hhdr_lb : (hdr.drop 4).take 2 = u16Bytes pbs.length := by
    have hd : hdr.drop 4 = u16Bytes pbs.length ++ thbs := by
      have : hdr = (u8Bytes fbn ++ tcbs) ++ (u16Bytes pbs.length ++ thbs) := by
        simp [hdr, List.append_assoc]
      rw [this, List.drop_append_of_le_length (by simp [u8Bytes, htc3])]
      simp [u8Bytes, htc3]
    rw [hd, List.take_append_of_le_length (by simp [u16Bytes])]
    simp [u16Bytes]
  have hdec_hdr :
      Elixir.Cordial.Wire.IPv6Frame.«decode_header/2» (bin hdr) (.integer mn) =
        .ok (.tuple #[.atom "ok", .map [
          (.atom "payload_length", .integer pbs.length),
          (.atom "total_length", .integer (40 + pbs.length))]]) :=
    decode_header_ok hdr hhdr_len mn hmax40 (UInt8.ofNat (fbn % 256)) hhdr_head hfb_div pbs.length
      (by rw [hhdr_lb, u16Bytes_foldl pbs.length hp_lt]) (by omega)
  have htake1 :
      Elixir.Cordial.Wire.IPv6Frame.«take_raw/2» (bin (pkt ++ bad)) (.integer mn) =
        .ok (.tuple #[.atom "ok", bin pkt, bin bad]) := by
    have hge40 : (40 : Int) ≤ (mn : Int) := by omega
    have hne0 : ¬ ((40 : Int) + (pbs.length : Int) + (bad.length : Int) = 0) := by omega
    have hnot40 : ¬ ((40 : Int) + (pbs.length : Int) + (bad.length : Int) < 40) := by omega
    have hmb_hdr : Lynx.Term.Bitstring.matchBinary (bin (pkt ++ bad)) (.integer 40) 8 =
        some (bin hdr, bin (pbs ++ bad)) := by
      have h := matchBinary_prefix (pkt ++ bad) 40 (by simp [hpkt_len]; omega)
      have h1 : pkt ++ bad = hdr ++ (pbs ++ bad) := by rw [hpkt_eq, List.append_assoc]
      rw [h1, List.take_append_of_le_length (by omega),
        List.take_of_length_le (show hdr.length ≤ 40 by omega),
        List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
        List.nil_append] at h
      simpa [h1] using h
    have hmt_r := matchTail_aligned (pbs ++ bad)
    have hnot_short : ¬ ((pbs.length : Int) + (bad.length : Int) < (pbs.length : Int)) := by omega
    have hmb_pkt : Lynx.Term.Bitstring.matchBinary (bin (pkt ++ bad)) (.integer (40 + pbs.length)) 8 =
        some (bin pkt, bin bad) := by
      have h := matchBinary_prefix (pkt ++ bad) (40 + pbs.length) (by simp [hpkt_len])
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
        List.nil_append] at h
      simpa [Int.natCast_add] using h
    have hmt_bad := matchTail_aligned bad
    have hkeys :
        Lynx.Term.getMapKeys [.atom "payload_length", .atom "total_length"]
          (.map [(.atom "payload_length", .integer pbs.length),
                 (.atom "total_length", .integer (40 + (pbs.length : Int)))]) =
          [.integer pbs.length, .integer (40 + (pbs.length : Int))] := by
      simp [Lynx.Term.getMapKeys]
    simp only [Elixir.Cordial.Wire.IPv6Frame.«take_raw/2»,
      Elixir.Cordial.Wire.IPv6Frame.«take_complete_header/2»,
      Elixir.Cordial.Wire.IPv6Frame.«take_packet/3»,
      is_binary_bin, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2_integers»,
      hge40, ↓reduceIte, Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.tryWith,
      Lynx.Term.true, Lynx.Term.false, byte_size_bin, List.length_append, hpkt_len, Int.natCast_add,
      show ((40 : Nat) : Int) = 40 from rfl,
      Erlang.erlang.«==/2_integers», Erlang.erlang.«</2_integers»,
      hne0, hnot40, hnot_short, hmb_hdr, hmt_r, Lynx.Term.Bitstring.extract,
      hdec_hdr, hkeys, hmb_pkt, hmt_bad, bind, Except.bind, pure, Except.pure]
  have htake2 :
      Elixir.Cordial.Wire.IPv6Frame.«take_raw/2» (bin bad) (.integer mn) =
        .ok (errTerm (.tuple #[.atom "unexpected_ip_version", .integer (bfbn / 16)])) := by
    have hge40 : (40 : Int) ≤ (mn : Int) := by omega
    have hbad_cons : bad = UInt8.ofNat (bfbn % 256) :: btbs := rfl
    have hbf_toNat : (UInt8.ofNat (bfbn % 256)).toNat = bfbn := by
      rw [ui8_ofNat_toNat (bfbn % 256) (Nat.mod_lt _ (by decide))]
      exact Nat.mod_eq_of_lt (by omega)
    have hne0 : ¬ ((btbs.length : Int) + 1 = 0) := by omega
    have hbf_div_int : ((bfbn : Int) / 16) = ((bfbn / 16 : Nat) : Int) := by omega
    have hv' : ¬ ((bfbn : Int) / 16 = 6) := by omega
    by_cases hlt40 : bad.length < 40
    · have hlt40' : (btbs.length : Int) + 1 < 40 := by simp [hbad_cons] at hlt40; omega
      have hmi0 := matchInteger_byte_bin (UInt8.ofNat (bfbn % 256)) btbs
      rw [hbf_toNat] at hmi0
      have hmt0 := matchTail_aligned btbs
      rw [hbad_cons]
      simp [Elixir.Cordial.Wire.IPv6Frame.«take_raw/2»,
        Elixir.Cordial.Wire.IPv6Frame.«check_partial_header/3»,
        Elixir.Cordial.Error.«new/2», errTerm,
        hge40, hne0, hlt40', hmi0, hmt0, Lynx.Term.Bitstring.extract, hv']
    · have hnot40 : ¬ ((btbs.length : Int) + 1 < 40) := by simp [hbad_cons] at hlt40; omega
      let bhdr := bad.take 40
      let br := bad.drop 40
      have hbhdr_len : bhdr.length = 40 := by simp [bhdr]; omega
      have hbhdr_head : bhdr.head (by intro h; simp [h] at hbhdr_len) = UInt8.ofNat (bfbn % 256) := by
        simp [bhdr, hbad_cons]
      have hdec2 := decode_header_bad_version bhdr hbhdr_len mn hmax40 (UInt8.ofNat (bfbn % 256))
        hbhdr_head (by rw [hbf_toNat]; exact hbne6)
      rw [hbf_toNat] at hdec2
      have hmb_bhdr : Lynx.Term.Bitstring.matchBinary (bin (UInt8.ofNat (bfbn % 256) :: btbs)) (.integer 40) 8 =
          some (bin bhdr, bin br) := matchBinary_prefix bad 40 (by omega)
      have hmt_br := matchTail_aligned br
      rw [hbad_cons]
      simp [Elixir.Cordial.Wire.IPv6Frame.«take_raw/2»,
        Elixir.Cordial.Wire.IPv6Frame.«take_complete_header/2»,
        hge40, hne0, hnot40, hmb_bhdr, hmt_br, Lynx.Term.Bitstring.extract, hdec2, errTerm]
  have hdrain :
      Elixir.Cordial.Wire.IPv6Frame.«drain/3» (bin (pkt ++ bad)) (.integer mn) Lynx.Term.nil =
        .ok (.tuple #[.atom "error", Lynx.Term.list [bin pkt],
          errObj (.tuple #[.atom "unexpected_ip_version", .integer (bfbn / 16)])]) := by
    rw [Elixir.Cordial.Wire.IPv6Frame.«drain/3»]
    simp only [htake1, bind, Except.bind]
    rw [Elixir.Cordial.Wire.IPv6Frame.«drain/3»]
    simp only [htake2, errTerm, bind, Except.bind, pure, Except.pure]
  have hfeed :
      Elixir.Cordial.Wire.IPv6Frame.«feed/3» (bin []) (bin (pkt ++ bad)) (.integer mn) =
        .ok (.tuple #[.atom "error", Lynx.Term.list [bin pkt],
          errObj (.tuple #[.atom "unexpected_ip_version", .integer (bfbn / 16)])]) := by
    rw [feed_eq_drain [] (pkt ++ bad) mn hmax40, List.nil_append, hdrain]
    simp only [bind, Except.bind, pure, Except.pure]
    rw [reverse1_list]
    rfl
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«ipv6_feed_preserves_valid_prefix:ensures/7»,
    show (Lynx.Term.bitstring ⟨tcbs.toArray⟩ 0 tcvalid) = bin tcbs from rfl,
    show (Lynx.Term.bitstring ⟨thbs.toArray⟩ 0 thvalid) = bin thbs from rfl,
    show (Lynx.Term.bitstring ⟨pbs.toArray⟩ 0 pvalid) = bin pbs from rfl,
    show (Lynx.Term.bitstring ⟨btbs.toArray⟩ 0 btvalid) = bin btbs from rfl,
    show (Lynx.Term.bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = bin [] from rfl,
    integerSegment_u8_big, integerSegment_u16_big, binarySegment_bin, append_bin, Except.bind,
    show u8Bytes fbn ++ (tcbs ++ (u16Bytes pbs.length ++ (thbs ++ pbs))) = pkt from rfl,
    show u8Bytes bfbn ++ btbs = bad from rfl,
    hfeed, Elixir.Cordial.Error.«new/2», errObj, Erlang.erlang.«=:=/2_self»]

end IPv6FrameProofs
