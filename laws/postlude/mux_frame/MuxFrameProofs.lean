module

public import Lynx
public import Elixir.Cordial.Wire.MuxFrame
public import Elixir.Cordial.WireLawsTest

@[expose] public section

namespace MuxFrameProofs

private def u32Bytes (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n % 256),
   UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat ((n / 65536) % 256),
   UInt8.ofNat ((n / 16777216) % 256)]

private theorem ui8_ofNat_toNat (x : Nat) (hx : x < 256) : (UInt8.ofNat x).toNat = x := by
  change (BitVec.ofNat 8 x).toNat = x
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hx

private theorem u32Bytes_foldr (n : Nat) (hn : n < 2 ^ 32) :
    (u32Bytes n).foldr (fun byte value => byte.toNat + 256 * value) 0 = n := by
  simp only [u32Bytes, List.foldr_cons, List.foldr_nil,
    ui8_ofNat_toNat (n % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 256) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 65536) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 16777216) % 256) (Nat.mod_lt _ (by decide))]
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
  have hlt : 7 - j < 8 := by omega
  simp only [BitVec.getMsbD, BitVec.getLsbD, show 8 - 1 - j = 7 - j by omega,
    hj, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  have hval : (UInt8.ofNat x).toBitVec.toNat = x := ui8_ofNat_toNat x hx
  rw [hval]

private theorem integerBits_little_32_eq_toBits (n : Nat) :
    Lynx.Term.Bitstring.integerBits (n : Int) 32 Bool.true =
      Lynx.Term.Bitstring.toBits ⟨(u32Bytes n).toArray⟩ 0 := by
  apply List.ext_getElem
  · rw [Lynx.Term.Bitstring.integerBits_length, Lynx.Term.Bitstring.toBits_length_aligned]
    rfl
  · intro i h1 h2
    simp only [Lynx.Term.Bitstring.integerBits_length] at h1
    simp only [Lynx.Term.Bitstring.integerBits, Lynx.Term.Bitstring.toBits,
      List.getElem_map, List.getElem_range, ↓reduceIte]
    have hidx : i / 8 < (ByteArray.mk (u32Bytes n).toArray).size := by
      change i / 8 < 4; omega
    rw [getElem!_pos _ (i / 8) hidx]
    have hshift : i / 8 * 8 + (min 8 (32 - i / 8 * 8) - 1 - i % 8) = i / 8 * 8 + (7 - i % 8) := by
      omega
    rw [hshift, ← Int.natCast_shiftRight]
    have hmod : (((n >>> (i / 8 * 8 + (7 - i % 8)) : Nat) : Int) % 2 == 1) =
        decide ((n / 2 ^ (i / 8 * 8 + (7 - i % 8))) % 2 = 1) := by
      rw [Nat.shiftRight_eq_div_pow]
      change ((Int.ofNat (n / 2 ^ (i / 8 * 8 + (7 - i % 8)) % 2)) == Int.ofNat 1) = _
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨Int.ofNat.inj, congrArg Int.ofNat⟩
    rw [hmod]
    have hq : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
    have hr : i % 8 < 8 := Nat.mod_lt _ (by decide)
    have hk : 7 - i % 8 < 8 := by omega
    rcases hq with hq | hq | hq | hq
    · simp only [hq, ByteArray.getElem_eq_getElem_data, u32Bytes, List.getElem_toArray,
        List.getElem_cons_zero, Nat.zero_mul, Nat.zero_add]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk]
    · simp only [hq, ByteArray.getElem_eq_getElem_data, u32Bytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero, Nat.one_mul]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]
    · simp only [hq, ByteArray.getElem_eq_getElem_data, u32Bytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (65536 : Nat) = 2 ^ 16 from rfl, ← Nat.pow_add]
    · simp only [hq, ByteArray.getElem_eq_getElem_data, u32Bytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (16777216 : Nat) = 2 ^ 24 from rfl, ← Nat.pow_add]

private theorem integerSegment_u32_little (n : Nat) :
    Lynx.Term.Bitstring.integerSegment (.integer n) (.integer 32) 1 Bool.true =
      .ok (.bitstring ⟨(u32Bytes n).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
  simp only [Lynx.Term.Bitstring.integerSegment]
  change Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (n : Int) 32 Bool.true)) = _
  rw [integerBits_little_32_eq_toBits, Lynx.Term.Bitstring.ofBits_toBits_aligned]

theorem mux_frame_raw_roundtrip (version message tag payload : Lynx.Term)
    (requires :
      Elixir.Cordial.WireLawsTest.«mux_frame_raw_roundtrip:requires/4»
        version message tag payload = .ok Lynx.Term.true) :
    Elixir.Cordial.WireLawsTest.«mux_frame_raw_roundtrip:ensures/4»
        version message tag payload = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.WireLawsTest.«mux_frame_raw_roundtrip:requires/4»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hv0⟩, hvmax⟩, hm⟩, hm0⟩, hmmax⟩, ht⟩, ht0⟩, htmax⟩, hbin⟩, hlen⟩
  cases version <;> simp [Erlang.erlang.«is_integer/1»] at hv
  rename_i v
  cases message <;> simp [Erlang.erlang.«is_integer/1»] at hm
  rename_i m
  cases tag <;> simp [Erlang.erlang.«is_integer/1»] at ht
  rename_i t
  cases payload <;> simp [Erlang.erlang.«is_binary/1»] at hbin
  rename_i bytes trailing valid
  have htr0 : trailing = 0 := by
    rcases trailing with ⟨tr, htr⟩
    cases tr with
    | zero => rfl
    | succ _ => simp at hbin
  subst htr0
  simp at hv0 hvmax hm0 hmmax ht0 htmax
  simp [Erlang.erlang.«byte_size/1»] at hlen
  obtain ⟨vn, rfl⟩ := Int.eq_ofNat_of_zero_le hv0
  obtain ⟨mn, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  obtain ⟨tn, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  rcases bytes with ⟨⟨bs⟩⟩
  have hv_lt : vn < 2 ^ 32 := by omega
  have hm_lt : mn < 2 ^ 32 := by omega
  have ht_lt : tn < 2 ^ 32 := by omega
  have hlen_bs : bs.length ≤ 16777200 := by
    simp [ByteArray.size] at hlen; omega
  have hsz_lt : 16 + bs.length < 2 ^ 32 := by omega
  let total := 16 + bs.length
  let tail3 : List UInt8 := u32Bytes tn ++ bs
  let tail2 : List UInt8 := u32Bytes mn ++ tail3
  let tail1 : List UInt8 := u32Bytes vn ++ tail2
  let full : List UInt8 := u32Bytes total ++ tail1
  have hnot_big : ¬ (4294967295 : Int) < (total : Int) := by omega
  have hnot_max : ¬ (16777216 : Int) < (total : Int) := by omega
  have hnot_lt16 : ¬ (total : Int) < 16 := by omega
  have hnot_lt_bs : ¬ (bs.length : Int) < (bs.length : Int) := by omega
  have hsz_eq : (ByteArray.mk bs.toArray).size = bs.length := by simp [ByteArray.size]
  have hfull_len : (ByteArray.mk full.toArray).size = total := by
    simp [ByteArray.size, full, tail1, tail2, tail3, u32Bytes, total]; omega
  have hpayload_aligned :
      Lynx.Term.Bitstring.binarySegment
        (Lynx.Term.bitstring ⟨bs.toArray⟩ 0 valid) (Lynx.Term.atom "all") 8 =
        .ok (Lynx.Term.bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) :=
    Lynx.Term.Bitstring.binarySegment_aligned ⟨bs.toArray⟩
  have henc :
      Elixir.Cordial.Wire.MuxFrame.«encode_raw/4»
        (.integer vn) (.integer mn) (.integer tn) (.bitstring ⟨bs.toArray⟩ 0 valid) =
      .ok (.tuple #[.atom "ok", .bitstring ⟨full.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)]) := by
    have htotal : (16 : Int) + (bs.length : Int) = (total : Int) := by omega
    simp [Elixir.Cordial.Wire.MuxFrame.«encode_raw/4»,
      Elixir.Cordial.Wire.MuxFrame.«encode_raw/5»,
      Erlang.erlang.«is_integer/1», Erlang.erlang.«is_binary/1», Erlang.erlang.«byte_size/1»,
      hv0, hvmax, hm0, hmmax, ht0, htmax, hsz_eq, htotal, hnot_max, hnot_big,
      integerSegment_u32_little, hpayload_aligned]
    simp [Except.bind, Lynx.Term.Bitstring.append_bytes, full, tail1, tail2, tail3]
  have hmi0 :
      Lynx.Term.Bitstring.matchInteger
        (.bitstring ⟨full.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
        (.integer 32) 1 Bool.false Bool.true =
      some (.integer total,
        .bitstring ⟨tail1.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes
      (u32Bytes total) tail1
      (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32Bytes])
    rw [u32Bytes_foldr total hsz_lt] at h
    exact h
  have hmi1 :
      Lynx.Term.Bitstring.matchInteger
        (.bitstring ⟨tail1.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
        (.integer 32) 1 Bool.false Bool.true =
      some (.integer vn,
        .bitstring ⟨tail2.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes
      (u32Bytes vn) tail2
      (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32Bytes])
    rw [u32Bytes_foldr vn hv_lt] at h
    exact h
  have hmi2 :
      Lynx.Term.Bitstring.matchInteger
        (.bitstring ⟨tail2.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
        (.integer 32) 1 Bool.false Bool.true =
      some (.integer mn,
        .bitstring ⟨tail3.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes
      (u32Bytes mn) tail3
      (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32Bytes])
    rw [u32Bytes_foldr mn hm_lt] at h
    exact h
  have hmi3 :
      Lynx.Term.Bitstring.matchInteger
        (.bitstring ⟨tail3.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
        (.integer 32) 1 Bool.false Bool.true =
      some (.integer tn,
        .bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes
      (u32Bytes tn) bs
      (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32Bytes])
    rw [u32Bytes_foldr tn ht_lt] at h
    exact h
  have hmt_bs :
      Lynx.Term.Bitstring.matchTail
        (.bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
        (.atom "all") 8 = Bool.true := by
    simp only [Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.bitSize]
    by_cases h0 : (ByteArray.mk bs.toArray).size = 0 <;> simp [h0]
  have hmb :
      Lynx.Term.Bitstring.matchBinary
        (.bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
        (.integer bs.length) 8 =
      some (.bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _),
        .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
    have hle : bs.length * 8 ≤ Lynx.Term.Bitstring.bitSize ⟨bs.toArray⟩ 0 := by
      simp only [Lynx.Term.Bitstring.bitSize, hsz_eq]
      by_cases h0 : bs.length = 0 <;> simp [h0]
    simp [Lynx.Term.Bitstring.matchBinary, hle, show bs.length * 8 / 8 = bs.length by omega]
  have hdec :
      Elixir.Cordial.Wire.MuxFrame.«decode_raw/1»
        (.bitstring ⟨full.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
      .ok (.tuple #[.atom "ok",
        .tuple #[.integer vn, .integer mn, .integer tn, .bitstring ⟨bs.toArray⟩ 0 valid]]) := by
    have hsub : ((total : Int) - 16) = (bs.length : Int) := by omega
    have hnot_full_lt16 : ¬ ((ByteArray.mk full.toArray).size : Int) < 16 := by
      rw [hfull_len]; omega
    simp only [Elixir.Cordial.Wire.MuxFrame.«decode_raw/1»,
      Elixir.Cordial.Wire.MuxFrame.«decode_raw/2»,
      Elixir.Cordial.Wire.MuxFrame.«take_raw/2»,
      Erlang.erlang.«is_binary/1», Erlang.erlang.«byte_size/1»,
      hmi0, hmi1, hmi2, hmi3, Lynx.Term.Bitstring.extract, hmt_bs]
    simp [hnot_full_lt16, hnot_lt16, hnot_max, hsz_eq, hsub, hmb, hnot_lt_bs,
      Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.bitSize]
    rfl
  simp [Elixir.Cordial.WireLawsTest.«mux_frame_raw_roundtrip:ensures/4», henc, hdec]

theorem mux_frame_raw_rejects_oversized (version message tag payload max_frame_size : Lynx.Term)
    (requires :
      Elixir.Cordial.WireLawsTest.«mux_frame_raw_rejects_oversized:requires/5»
        version message tag payload max_frame_size = .ok Lynx.Term.true) :
    Elixir.Cordial.WireLawsTest.«mux_frame_raw_rejects_oversized:ensures/5»
        version message tag payload max_frame_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.WireLawsTest.«mux_frame_raw_rejects_oversized:requires/5»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hv0⟩, hvmax⟩, hm⟩, hm0⟩, hmmax⟩, ht⟩, ht0⟩, htmax⟩, hbin⟩, hmax⟩, hmax16⟩, hoversize⟩
  cases version <;> simp [Erlang.erlang.«is_integer/1»] at hv
  rename_i v
  cases message <;> simp [Erlang.erlang.«is_integer/1»] at hm
  rename_i m
  cases tag <;> simp [Erlang.erlang.«is_integer/1»] at ht
  rename_i t
  cases payload <;> simp [Erlang.erlang.«is_binary/1»] at hbin
  rename_i bytes trailing valid
  have htr0 : trailing = 0 := by
    rcases trailing with ⟨tr, htr⟩
    cases tr with
    | zero => rfl
    | succ _ => simp at hbin
  subst htr0
  cases max_frame_size <;> simp [Erlang.erlang.«is_integer/1»] at hmax
  rename_i maxSz
  simp at hv0 hvmax hm0 hmmax ht0 htmax hmax16
  simp [Erlang.erlang.«byte_size/1»] at hoversize
  have hgt : maxSz < 16 + (bytes.size : Int) := by omega
  simp [Elixir.Cordial.WireLawsTest.«mux_frame_raw_rejects_oversized:ensures/5»,
    Elixir.Cordial.Wire.MuxFrame.«encode_raw/5»,
    Elixir.Cordial.Error.«new/2»,
    Erlang.erlang.«is_integer/1», Erlang.erlang.«is_binary/1», Erlang.erlang.«byte_size/1»,
    hv0, hvmax, hm0, hmmax, ht0, htmax, hmax16, hgt]

end MuxFrameProofs
