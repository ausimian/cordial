module

public import Lynx
public import Erlang.lists
public import Elixir.Cordial.Error
public import Elixir.Cordial.Wire.XPC
public import Elixir.Cordial.HTTP2XPCLawsTest

@[expose] public section

namespace XPCProofs

open Lynx.Term.Bitstring

private def bin (bs : List UInt8) : Lynx.Term :=
  .bitstring ⟨bs.toArray⟩ 0 (valid_aligned _)

@[simp] private theorem except_bind_ok {α β : Type} (a : α) (f : α → Except Lynx.Exception β) :
    Except.bind (Except.ok a) f = f a := rfl

@[simp] private theorem is_binary_ba (b : ByteArray) (v : Valid b 0) :
    Erlang.erlang.«is_binary/1» (.bitstring b 0 v) = .ok Lynx.Term.true := rfl

@[simp] private theorem byte_size_ba (b : ByteArray) (v : Valid b 0) :
    Erlang.erlang.«byte_size/1» (.bitstring b 0 v) = .ok (.integer b.size) := rfl

@[simp] private theorem is_binary_bin (bs : List UInt8) :
    Erlang.erlang.«is_binary/1» (bin bs) = .ok Lynx.Term.true := rfl

@[simp] private theorem byte_size_bin (bs : List UInt8) :
    Erlang.erlang.«byte_size/1» (bin bs) = .ok (.integer bs.length) := by
  simp [bin, ByteArray.size]

private theorem append_bin (a b : List UInt8) :
    append (bin a) (bin b) = .ok (bin (a ++ b)) := by
  simp [bin, append_bytes]

private theorem binarySegment_bin (bs : List UInt8) :
    binarySegment (bin bs) (.atom "all") 8 = .ok (bin bs) :=
  binarySegment_aligned ⟨bs.toArray⟩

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

/-! Little-endian u32, u64, and signed i64 byte helpers. -/

private def u32Bytes (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n % 256),
   UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat ((n / 65536) % 256),
   UInt8.ofNat ((n / 16777216) % 256)]

private def u64Bytes (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n % 256),
   UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat ((n / 65536) % 256),
   UInt8.ofNat ((n / 16777216) % 256),
   UInt8.ofNat ((n / 4294967296) % 256),
   UInt8.ofNat ((n / 1099511627776) % 256),
   UInt8.ofNat ((n / 281474976710656) % 256),
   UInt8.ofNat ((n / 72057594037927936) % 256)]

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

private theorem u64Bytes_foldr (n : Nat) (hn : n < 2 ^ 64) :
    (u64Bytes n).foldr (fun byte value => byte.toNat + 256 * value) 0 = n := by
  simp only [u64Bytes, List.foldr_cons, List.foldr_nil,
    ui8_ofNat_toNat (n % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 256) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 65536) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 16777216) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 4294967296) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 1099511627776) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 281474976710656) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 72057594037927936) % 256) (Nat.mod_lt _ (by decide))]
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

private theorem integerBits_little_32_eq_toBits (n : Nat) :
    integerBits (n : Int) 32 Bool.true = toBits ⟨(u32Bytes n).toArray⟩ 0 := by
  apply List.ext_getElem
  · rw [integerBits_length, toBits_length_aligned]; rfl
  · intro i h1 h2
    simp only [integerBits_length] at h1
    simp only [integerBits, toBits, List.getElem_map, List.getElem_range, ↓reduceIte]
    have hidx : i / 8 < (ByteArray.mk (u32Bytes n).toArray).size := by change i / 8 < 4; omega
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

private theorem integerBits_little_64_eq_toBits (n : Nat) :
    integerBits (n : Int) 64 Bool.true = toBits ⟨(u64Bytes n).toArray⟩ 0 := by
  apply List.ext_getElem
  · rw [integerBits_length, toBits_length_aligned]; rfl
  · intro i h1 h2
    simp only [integerBits_length] at h1
    simp only [integerBits, toBits, List.getElem_map, List.getElem_range, ↓reduceIte]
    have hidx : i / 8 < (ByteArray.mk (u64Bytes n).toArray).size := by change i / 8 < 8; omega
    rw [getElem!_pos _ (i / 8) hidx]
    have hshift : i / 8 * 8 + (min 8 (64 - i / 8 * 8) - 1 - i % 8) = i / 8 * 8 + (7 - i % 8) := by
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
    have hq : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
              i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
    have hr : i % 8 < 8 := Nat.mod_lt _ (by decide)
    have hk : 7 - i % 8 < 8 := by omega
    rcases hq with hq | hq | hq | hq | hq | hq | hq | hq
    · simp only [hq, ByteArray.getElem_eq_getElem_data, u64Bytes, List.getElem_toArray,
        List.getElem_cons_zero, Nat.zero_mul, Nat.zero_add]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk]
    · simp only [hq, ByteArray.getElem_eq_getElem_data, u64Bytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero, Nat.one_mul]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]
    · simp only [hq, ByteArray.getElem_eq_getElem_data, u64Bytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (65536 : Nat) = 2 ^ 16 from rfl, ← Nat.pow_add]
    · simp only [hq, ByteArray.getElem_eq_getElem_data, u64Bytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (16777216 : Nat) = 2 ^ 24 from rfl, ← Nat.pow_add]
    · simp only [hq, ByteArray.getElem_eq_getElem_data, u64Bytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (4294967296 : Nat) = 2 ^ 32 from rfl, ← Nat.pow_add]
    · simp only [hq, ByteArray.getElem_eq_getElem_data, u64Bytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (1099511627776 : Nat) = 2 ^ 40 from rfl, ← Nat.pow_add]
    · simp only [hq, ByteArray.getElem_eq_getElem_data, u64Bytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (281474976710656 : Nat) = 2 ^ 48 from rfl, ← Nat.pow_add]
    · simp only [hq, ByteArray.getElem_eq_getElem_data, u64Bytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (72057594037927936 : Nat) = 2 ^ 56 from rfl, ← Nat.pow_add]

private theorem integerSegment_u32_little (n : Nat) :
    integerSegment (.integer n) (.integer 32) 1 Bool.true = .ok (bin (u32Bytes n)) := by
  simp only [integerSegment]
  change Except.ok (ofBits (integerBits (n : Int) 32 Bool.true)) = _
  rw [integerBits_little_32_eq_toBits, ofBits_toBits_aligned]
  rfl

private theorem integerSegment_u64_little (n : Nat) :
    integerSegment (.integer n) (.integer 64) 1 Bool.true = .ok (bin (u64Bytes n)) := by
  simp only [integerSegment]
  change Except.ok (ofBits (integerBits (n : Int) 64 Bool.true)) = _
  rw [integerBits_little_64_eq_toBits, ofBits_toBits_aligned]
  rfl

private theorem matchInteger_u32_little (n : Nat) (hn : n < 2 ^ 32) (rest : List UInt8) :
    matchInteger (bin (u32Bytes n ++ rest)) (.integer 32) 1 Bool.false Bool.true =
      some (.integer n, bin rest) := by
  have h := matchInteger_little_bytes (u32Bytes n) rest (valid_aligned _) 32 rfl
  rw [u32Bytes_foldr n hn] at h
  exact h

private theorem matchInteger_u64_little (n : Nat) (hn : n < 2 ^ 64) (rest : List UInt8) :
    matchInteger (bin (u64Bytes n ++ rest)) (.integer 64) 1 Bool.false Bool.true =
      some (.integer n, bin rest) := by
  have h := matchInteger_little_bytes (u64Bytes n) rest (valid_aligned _) 64 rfl
  rw [u64Bytes_foldr n hn] at h
  exact h

/-! Signed 64-bit little-endian round-trip via two's complement `u = (n % 2^64).toNat`. -/

private theorem int_shiftRight_sub_pow64_mod2 (u : Nat) (shift : Nat) (hshift : shift < 64) :
    (((u : Int) - (2 ^ 64 : Int)) >>> shift) % 2 = ((u : Int) >>> shift) % 2 := by
  have hdiv : ∀ (x : Int), x >>> shift = x / ((2 ^ shift : Nat) : Int) :=
    fun x => Int.shiftRight_eq_div_pow x shift
  rw [hdiv, hdiv]
  have hpow : (2 ^ 64 : Int) = ((2 ^ (64 - shift) : Nat) : Int) * ((2 ^ shift : Nat) : Int) := by
    have : 2 ^ 64 = 2 ^ (64 - shift) * 2 ^ shift := by
      rw [← Nat.pow_add]; congr 1; omega
    exact_mod_cast this
  have hpos : (0 : Int) < ((2 ^ shift : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos shift)
  have hneg : -(((2 ^ (64 - shift) : Nat) : Int) * ((2 ^ shift : Nat) : Int)) =
      (-((2 ^ (64 - shift) : Nat) : Int)) * ((2 ^ shift : Nat) : Int) := by
    rw [Int.neg_mul]
  rw [hpow, Int.sub_eq_add_neg, hneg, Int.add_mul_ediv_right _ _ (by omega)]
  have heven : (2 : Int) ∣ ((2 ^ (64 - shift) : Nat) : Int) := by
    have : 2 ∣ 2 ^ (64 - shift) := by simpa using Nat.pow_dvd_pow 2 (show 1 ≤ 64 - shift by omega)
    exact_mod_cast this
  rcases heven with ⟨k, hk⟩
  rw [hk]
  omega

private theorem integerBits_i64_eq_u64 (n : Int) (hlo : -9223372036854775808 ≤ n)
    (hhi : n ≤ 9223372036854775807) :
    let u : Nat := (n % (2 ^ 64 : Int)).toNat
    integerBits n 64 Bool.true = integerBits (u : Int) 64 Bool.true := by
  intro u
  by_cases hnonneg : 0 ≤ n
  · have hu : (u : Int) = n := by dsimp [u]; omega
    rw [hu]
  · have hu : n = (u : Int) - (2 ^ 64 : Int) := by dsimp [u]; omega
    rw [hu]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [integerBits_length] at h1
      simp only [integerBits, List.getElem_map, List.getElem_range, ↓reduceIte]
      have hshift : i / 8 * 8 + (min 8 (64 - i / 8 * 8) - 1 - i % 8) < 64 := by omega
      rw [int_shiftRight_sub_pow64_mod2 u _ hshift]

private theorem integerSegment_i64_little (n : Int) (hlo : -9223372036854775808 ≤ n)
    (hhi : n ≤ 9223372036854775807) :
    let u : Nat := (n % (2 ^ 64 : Int)).toNat
    integerSegment (.integer n) (.integer 64) 1 Bool.true = .ok (bin (u64Bytes u)) := by
  intro u
  simp only [integerSegment]
  change Except.ok (ofBits (integerBits n 64 Bool.true)) = _
  rw [integerBits_i64_eq_u64 n hlo hhi, integerBits_little_64_eq_toBits, ofBits_toBits_aligned]
  rfl

private theorem matchInteger_i64_little (n : Int) (hlo : -9223372036854775808 ≤ n)
    (hhi : n ≤ 9223372036854775807) (rest : List UInt8) :
    let u : Nat := (n % (2 ^ 64 : Int)).toNat
    matchInteger (bin (u64Bytes u ++ rest)) (.integer 64) 1 Bool.true Bool.true =
      some (.integer n, bin rest) := by
  intro u
  have hu_lt : u < 2 ^ 64 := by dsimp [u]; omega
  have huns := matchInteger_u64_little u hu_lt rest
  simp only [bin, matchInteger] at huns ⊢
  have hlen : 64 ≤ (toBits ⟨(u64Bytes u ++ rest).toArray⟩ 0).length := by
    rw [toBits_length_aligned]; simp [ByteArray.size, u64Bytes]; omega
  simp only [show (0 : Int) ≤ 64 by decide, show (1 : Nat) ≤ 1 by decide,
    show (1 : Nat) ≤ 256 by decide, and_self, ↓reduceIte,
    show (64 : Int).toNat * 1 = 64 from rfl, hlen] at huns ⊢
  have hdec_eq : decodeInteger ((toBits ⟨(u64Bytes u ++ rest).toArray⟩ 0).take 64) Bool.true = u := by
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
      Lynx.Term.integer.injEq] at huns
    exact Int.ofNat.inj huns.1
  have hrest_eq : ofBits ((toBits ⟨(u64Bytes u ++ rest).toArray⟩ 0).drop 64) =
      .bitstring ⟨rest.toArray⟩ 0 (valid_aligned _) := by
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at huns
    exact huns.2
  rw [hdec_eq, hrest_eq]
  congr 1
  refine Prod.ext ?_ rfl
  congr 1
  by_cases hnonneg : 0 ≤ n
  · have hu : (u : Int) = n := by dsimp [u]; omega
    have hlt : ¬ (u ≥ 2 ^ 63) := by omega
    simp [hlt, hu]
  · have hmod : n % 18446744073709551616 = n + 18446744073709551616 := by omega
    have hu_eq : (u : Int) = n + 18446744073709551616 := by
      dsimp [u]
      rw [hmod]
      exact Int.toNat_of_nonneg (by omega)
    have hge : u ≥ 2 ^ 63 := by omega
    simp only [Bool.true_and, show (64 : Nat) > 0 by decide, hge, decide_true, ↓reduceIte]
    refine Prod.ext (congrArg Lynx.Term.integer ?_) rfl
    change (u : Int) - 18446744073709551616 = n
    omega

/-! Concrete constant byte sequences and literal segment lemmas for XPC headers/tags. -/

private def wrapMagicBytes : List UInt8 := u32Bytes 699403154
private def objMagicBytes : List UInt8 := u32Bytes 1108555586
private def objVerBytes : List UInt8 := u32Bytes 5

private theorem integerSegment_wrapMagic :
    integerSegment (.integer 699403154) (.integer 32) 1 Bool.true = .ok (bin wrapMagicBytes) :=
  integerSegment_u32_little 699403154

private theorem integerSegment_objMagic :
    integerSegment (.integer 1108555586) (.integer 32) 1 Bool.true = .ok (bin objMagicBytes) :=
  integerSegment_u32_little 1108555586

private theorem integerSegment_objVer :
    integerSegment (.integer 5) (.integer 32) 1 Bool.true = .ok (bin objVerBytes) :=
  integerSegment_u32_little 5

private theorem integerSegment_u32_0 :
    integerSegment (.integer 0) (.integer 32) 1 Bool.true = .ok (bin (u32Bytes 0)) :=
  integerSegment_u32_little 0

private theorem integerSegment_u32_1 :
    integerSegment (.integer 1) (.integer 32) 1 Bool.true = .ok (bin (u32Bytes 1)) :=
  integerSegment_u32_little 1

private theorem integerSegment_u32_4 :
    integerSegment (.integer 4) (.integer 32) 1 Bool.true = .ok (bin (u32Bytes 4)) :=
  integerSegment_u32_little 4

private theorem integerSegment_u64_0 :
    integerSegment (.integer 0) (.integer 64) 1 Bool.true = .ok (bin (u64Bytes 0)) :=
  integerSegment_u64_little 0

private theorem integerSegment_u64_20 :
    integerSegment (.integer 20) (.integer 64) 1 Bool.true = .ok (bin (u64Bytes 20)) :=
  integerSegment_u64_little 20

private theorem integerSegment_tag_null :
    integerSegment (.integer 4096) (.integer 32) 1 Bool.true = .ok (bin (u32Bytes 4096)) :=
  integerSegment_u32_little 4096

private theorem integerSegment_tag_i64 :
    integerSegment (.integer 12288) (.integer 32) 1 Bool.true = .ok (bin (u32Bytes 12288)) :=
  integerSegment_u32_little 12288

private theorem integerSegment_tag_u64 :
    integerSegment (.integer 16384) (.integer 32) 1 Bool.true = .ok (bin (u32Bytes 16384)) :=
  integerSegment_u32_little 16384

private theorem integerSegment_tag_date :
    integerSegment (.integer 28672) (.integer 32) 1 Bool.true = .ok (bin (u32Bytes 28672)) :=
  integerSegment_u32_little 28672

private theorem integerSegment_tag_data :
    integerSegment (.integer 32768) (.integer 32) 1 Bool.true = .ok (bin (u32Bytes 32768)) :=
  integerSegment_u32_little 32768

private theorem integerSegment_tag_uuid :
    integerSegment (.integer 40960) (.integer 32) 1 Bool.true = .ok (bin (u32Bytes 40960)) :=
  integerSegment_u32_little 40960

private theorem integerSegment_tag_array :
    integerSegment (.integer 57344) (.integer 32) 1 Bool.true = .ok (bin (u32Bytes 57344)) :=
  integerSegment_u32_little 57344

private theorem integerSegment_tag_dict :
    integerSegment (.integer 61440) (.integer 32) 1 Bool.true = .ok (bin (u32Bytes 61440)) :=
  integerSegment_u32_little 61440

private theorem matchInteger_wrapMagic (rest : List UInt8) :
    matchInteger (bin (wrapMagicBytes ++ rest)) (.integer 32) 1 Bool.false Bool.true =
      some (.integer 699403154, bin rest) :=
  matchInteger_u32_little 699403154 (by decide) rest

private theorem matchInteger_objMagic (rest : List UInt8) :
    matchInteger (bin (objMagicBytes ++ rest)) (.integer 32) 1 Bool.false Bool.true =
      some (.integer 1108555586, bin rest) :=
  matchInteger_u32_little 1108555586 (by decide) rest

private theorem matchInteger_objVer (rest : List UInt8) :
    matchInteger (bin (objVerBytes ++ rest)) (.integer 32) 1 Bool.false Bool.true =
      some (.integer 5, bin rest) :=
  matchInteger_u32_little 5 (by decide) rest

/-! Shared envelope lemmas for `encode_object` and `decode_object`. -/

private theorem bin_nil : bin [] = .bitstring ⟨⟨[]⟩⟩ 0 (valid_aligned _) := rfl

private theorem decode_message_of_take (x msg : Lynx.Term)
    (hbin : Erlang.erlang.«is_binary/1» x = .ok Lynx.Term.true)
    (htake : Elixir.Cordial.Wire.XPC.«take_message/2» x (.integer 16777216) =
      .ok (.tuple #[.atom "ok", msg, bin []])) :
    Elixir.Cordial.Wire.XPC.«decode_message/1» x = .ok (.tuple #[.atom "ok", msg]) := by
  simp [Elixir.Cordial.Wire.XPC.«decode_message/1», Elixir.Cordial.Wire.XPC.«decode_message/2»,
    hbin, htake, bin_nil]

private theorem decode_object_header_err_of_val (bs : List UInt8) (max_depth : Int) (err : Lynx.Term)
    (hval : Elixir.Cordial.Wire.XPC.«decode_value/3» (bin bs) (.integer 0) (.integer max_depth) =
      .ok (.tuple #[.atom "error", err])) :
    Elixir.Cordial.Wire.XPC.«decode_object_header/2» (bin (objMagicBytes ++ (objVerBytes ++ bs))) (.integer max_depth) =
      .ok (.tuple #[.atom "error", err]) := by
  have hm0 := matchInteger_objMagic (objVerBytes ++ bs)
  have hm1 := matchInteger_objVer bs
  have hmt := matchTail_aligned bs
  simp [Elixir.Cordial.Wire.XPC.«decode_object_header/2», hm0, hm1, hmt, extract, hval]

private theorem take_message_ge24 (bs : List UInt8) (m : Int) (hm : 0 ≤ m) (h24 : 24 ≤ bs.length) :
    Elixir.Cordial.Wire.XPC.«take_message/2» (bin bs) (.integer m) =
      Elixir.Cordial.Wire.XPC.«take_wrapper_message/2» (bin bs) (.integer m) := by
  simp [Elixir.Cordial.Wire.XPC.«take_message/2», hm, show ¬ ((bs.length : Int) < 24) by omega]

private theorem take_wrapper_header (fl bl mid : Nat) (rest : List UInt8) (m : Int)
    (hfl : fl < 2 ^ 32) (hbl : bl < 2 ^ 64) (hmid : mid < 2 ^ 64)
    (hm : 0 ≤ m) (hle_m : (bl : Int) ≤ m) (hnot_short : bl = 0 ∨ 8 ≤ bl)
    (hge_bl : bl ≤ rest.length) :
    Elixir.Cordial.Wire.XPC.«take_message/2»
      (bin (wrapMagicBytes ++ (u32Bytes fl ++ (u64Bytes bl ++ (u64Bytes mid ++ rest))))) (.integer m) =
      Elixir.Cordial.Wire.XPC.«decode_wrapper_body/5» (.integer fl) (.integer mid) (.integer bl) (bin rest) (.integer m) := by
  have hlen : (wrapMagicBytes ++ (u32Bytes fl ++ (u64Bytes bl ++ (u64Bytes mid ++ rest)))).length =
      24 + rest.length := by
    simp [wrapMagicBytes, u32Bytes, u64Bytes]; omega
  rw [take_message_ge24 _ m hm (by omega)]
  have hm0 := matchInteger_wrapMagic (u32Bytes fl ++ (u64Bytes bl ++ (u64Bytes mid ++ rest)))
  have hm1 := matchInteger_u32_little fl hfl (u64Bytes bl ++ (u64Bytes mid ++ rest))
  have hm2 := matchInteger_u64_little bl hbl (u64Bytes mid ++ rest)
  have hm3 := matchInteger_u64_little mid hmid rest
  have hmt := matchTail_aligned rest
  rcases hnot_short with rfl | hge8
  · simp [Elixir.Cordial.Wire.XPC.«take_wrapper_message/2», hm0, hm1, hm2, hm3, hmt, extract,
      show ¬ (m < 0) by omega, show ¬ ((rest.length : Int) < 0) by omega]
  · simp [Elixir.Cordial.Wire.XPC.«take_wrapper_message/2», hm0, hm1, hm2, hm3, hmt, extract,
      show ¬ (m < (bl : Int)) by omega,
      show ¬ ((bl : Int) < 8) by omega,
      show ¬ ((rest.length : Int) < (bl : Int)) by omega]

private theorem encode_object_of_val (val : Lynx.Term) (bs : List UInt8)
    (hval : Elixir.Cordial.Wire.XPC.«encode_value/3» val (.integer 0) (.integer 64) =
      .ok (.tuple #[.atom "ok", bin bs]))
    (hlen : 8 + bs.length ≤ 16777216) :
    Elixir.Cordial.Wire.XPC.«encode_object/1» val =
      .ok (.tuple #[.atom "ok", bin (objMagicBytes ++ (objVerBytes ++ bs))]) := by
  simp [Elixir.Cordial.Wire.XPC.«encode_object/1», Elixir.Cordial.Wire.XPC.«encode_object/3»,
    hval, show ¬ ((8 : Int) + (bs.length : Int) > 16777216) by omega,
    integerSegment_objMagic, integerSegment_objVer, binarySegment_bin, append_bin]

private theorem decode_object_of_val (bs : List UInt8) (res : Lynx.Term)
    (hval : Elixir.Cordial.Wire.XPC.«decode_value/3» (bin bs) (.integer 0) (.integer 64) =
      .ok (.tuple #[.atom "ok", res, bin []]))
    (hlen : 8 + bs.length ≤ 16777216) :
    Elixir.Cordial.Wire.XPC.«decode_object/1» (bin (objMagicBytes ++ (objVerBytes ++ bs))) =
      .ok (.tuple #[.atom "ok", res]) := by
  have hlen_full : (objMagicBytes ++ (objVerBytes ++ bs)).length = 8 + bs.length := by
    simp [objMagicBytes, objVerBytes, u32Bytes]; omega
  have hm0 := matchInteger_objMagic (objVerBytes ++ bs)
  have hm1 := matchInteger_objVer bs
  have hmt := matchTail_aligned bs
  simp [Elixir.Cordial.Wire.XPC.«decode_object/1», Elixir.Cordial.Wire.XPC.«decode_object/3»,
    Elixir.Cordial.Wire.XPC.«decode_object_header/2»,
    hlen_full, show ¬ (16777216 < 8 + (bs.length : Int)) by omega,
    show ¬ (8 + (bs.length : Int) < 8) by omega,
    hm0, hm1, hmt, extract, hval, bin_nil]

private theorem decode_object_err_of_val (bs : List UInt8) (err : Lynx.Term)
    (hval : Elixir.Cordial.Wire.XPC.«decode_value/3» (bin bs) (.integer 0) (.integer 64) =
      .ok (.tuple #[.atom "error", err]))
    (hlen : 8 + bs.length ≤ 16777216) :
    Elixir.Cordial.Wire.XPC.«decode_object/1» (bin (objMagicBytes ++ (objVerBytes ++ bs))) =
      .ok (.tuple #[.atom "error", err]) := by
  have hlen_full : (objMagicBytes ++ (objVerBytes ++ bs)).length = 8 + bs.length := by
    simp [objMagicBytes, objVerBytes, u32Bytes]; omega
  have hm0 := matchInteger_objMagic (objVerBytes ++ bs)
  have hm1 := matchInteger_objVer bs
  have hmt := matchTail_aligned bs
  simp [Elixir.Cordial.Wire.XPC.«decode_object/1», Elixir.Cordial.Wire.XPC.«decode_object/3»,
    Elixir.Cordial.Wire.XPC.«decode_object_header/2»,
    hlen_full, show ¬ (16777216 < 8 + (bs.length : Int)) by omega,
    show ¬ (8 + (bs.length : Int) < 8) by omega,
    hm0, hm1, hmt, extract, hval]

private theorem decode_value_step (tag : Nat) (htag : tag < 2 ^ 32) (rest : List UInt8)
    (max_depth : Int) (hmd : 0 ≤ max_depth) :
    Elixir.Cordial.Wire.XPC.«decode_value/3» (bin (u32Bytes tag ++ rest)) (.integer 0) (.integer max_depth) =
      Elixir.Cordial.Wire.XPC.«decode_by_type/4» (.integer tag) (bin rest) (.integer 0) (.integer max_depth) := by
  have hm := matchInteger_u32_little tag htag rest
  have hmt := matchTail_aligned rest
  rw [Elixir.Cordial.Wire.XPC.«decode_value/3».eq_def]
  simp [show ¬ ((0 : Int) > max_depth) by omega, hm, hmt, extract]

/-! Padding helper for `decode_data` / `encode_value({:data, ...})`. -/

private def padLen (n : Nat) : Nat := (4 - n % 4) % 4

private def padBytes (n : Nat) : List UInt8 :=
  match padLen n with
  | 0 => []
  | 1 => [0]
  | 2 => [0, 0]
  | _ => [0, 0, 0]

private theorem padBytes_length (n : Nat) : (padBytes n).length = padLen n := by
  unfold padBytes padLen
  have : (4 - n % 4) % 4 = 0 ∨ (4 - n % 4) % 4 = 1 ∨ (4 - n % 4) % 4 = 2 ∨ (4 - n % 4) % 4 = 3 := by
    omega
  rcases this with h | h | h | h <;> simp [h]

private theorem padding_nat (n : Nat) :
    Elixir.Cordial.Wire.XPC.«padding/1» (.integer n) = .ok (.integer (padLen n)) := by
  unfold Elixir.Cordial.Wire.XPC.«padding/1» padLen
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · simp [show (n : Int) % 4 = 0 by omega, h]
  · simp [show (n : Int) % 4 = 1 by omega, h]
  · simp [show (n : Int) % 4 = 2 by omega, h]
  · simp [show (n : Int) % 4 = 3 by omega, h]

private theorem zero_pad_nat (n : Nat) :
    Elixir.Cordial.Wire.XPC.«zero_pad/1» (.integer (padLen n)) = .ok (bin (padBytes n)) := by
  unfold padBytes padLen
  have : (4 - n % 4) % 4 = 0 ∨ (4 - n % 4) % 4 = 1 ∨ (4 - n % 4) % 4 = 2 ∨ (4 - n % 4) % 4 = 3 := by
    omega
  rcases this with h | h | h | h <;> simp [h, Elixir.Cordial.Wire.XPC.«zero_pad/1», bin]

/-! Law 1: xpc_header_only_roundtrip -/

private theorem xpc_header_only_enc (mid fl : Nat)
    (hidmax : (mid : Int) ≤ 18446744073709551615) (hflmax : (fl : Int) ≤ 4294967295) :
    Elixir.Cordial.Wire.XPC.«encode_message/3» (.atom "nil") (.integer mid) (.integer fl) =
      .ok (.tuple #[.atom "ok", bin (wrapMagicBytes ++ (u32Bytes fl ++ (u64Bytes 0 ++ u64Bytes mid)))]) := by
  simp [Elixir.Cordial.Wire.XPC.«encode_message/3», Elixir.Cordial.Wire.XPC.«encode_message/4»,
    Elixir.Cordial.Wire.XPC.«resolve_flags/2», Elixir.Cordial.Wire.XPC.«encode_wrapper/4»,
    hidmax, hflmax, integerSegment_wrapMagic, integerSegment_u32_little, integerSegment_u64_0,
    integerSegment_u64_little, append_bin]

private theorem xpc_header_only_pair (mid fl : Nat)
    (hidmax : (mid : Int) ≤ 18446744073709551615) (hflmax : (fl : Int) ≤ 4294967295) :
    ∃ w : Lynx.Term,
      Elixir.Cordial.Wire.XPC.«encode_message/3» (.atom "nil") (.integer mid) (.integer fl) =
        .ok (.tuple #[.atom "ok", w]) ∧
      Elixir.Cordial.Wire.XPC.«decode_message/1» w =
        .ok (.tuple #[.atom "ok",
          .map [(.atom "id", .integer mid), (.atom "flags", .integer fl), (.atom "body", .atom "nil")]]) := by
  let wire : List UInt8 := wrapMagicBytes ++ (u32Bytes fl ++ (u64Bytes 0 ++ u64Bytes mid))
  have hmid_lt : mid < 2 ^ 64 := by omega
  have hfl_lt : fl < 2 ^ 32 := by omega
  have hwire_len : wire.length = 24 := by simp [wire, wrapMagicBytes, u32Bytes, u64Bytes]
  refine ⟨bin wire, ?_, ?_⟩
  · exact xpc_header_only_enc mid fl hidmax hflmax
  · have hmid_app : u64Bytes mid ++ [] = u64Bytes mid := List.append_nil _
    have htake : Elixir.Cordial.Wire.XPC.«take_message/2» (bin wire) (.integer 16777216) =
        .ok (.tuple #[.atom "ok",
          .map [(.atom "id", .integer mid), (.atom "flags", .integer fl), (.atom "body", .atom "nil")],
          bin []]) := by
      have h := take_wrapper_header fl 0 mid [] 16777216 hfl_lt (by decide) hmid_lt
        (by decide) (by decide) (Or.inl rfl) (by decide)
      rw [hmid_app] at h
      exact h
    exact decode_message_of_take (bin wire) _ (is_binary_bin wire) htake

theorem xpc_header_only_roundtrip (msg_id flags : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«xpc_header_only_roundtrip:requires/2»
        msg_id flags = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«xpc_header_only_roundtrip:ensures/2»
        msg_id flags = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_header_only_roundtrip:requires/2»] at requires
  rcases requires with ⟨⟨⟨⟨⟨hid_int, hid0⟩, hidmax⟩, hfl_int⟩, hfl0⟩, hflmax⟩
  cases msg_id <;> simp [Erlang.erlang.«is_integer/1»] at hid_int
  rename_i mid_i
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hfl_int
  rename_i fl_i
  simp at hid0 hidmax hfl0 hflmax
  obtain ⟨mid, rfl⟩ := Int.eq_ofNat_of_zero_le hid0
  obtain ⟨fl, rfl⟩ := Int.eq_ofNat_of_zero_le hfl0
  obtain ⟨w, henc, hdec⟩ := xpc_header_only_pair mid fl hidmax hflmax
  unfold Elixir.Cordial.HTTP2XPCLawsTest.«xpc_header_only_roundtrip:ensures/2»
  rw [henc]
  simp only [bind, Except.bind, pure, Except.pure, hdec, Erlang.erlang.«=:=/2_self»]

/-! Law 2: xpc_empty_dict_control_roundtrip -/

private def emptyDictBody : List UInt8 := u32Bytes 61440 ++ (u32Bytes 4 ++ u32Bytes 0)
private def emptyDictPayload : List UInt8 := objMagicBytes ++ (objVerBytes ++ emptyDictBody)

private theorem encode_empty_dict_obj :
    Elixir.Cordial.Wire.XPC.«encode_object/3» (.map []) (.integer 16777216) (.integer 64) =
      .ok (.tuple #[.atom "ok", bin emptyDictPayload]) := by
  have hval : Elixir.Cordial.Wire.XPC.«encode_value/3» (.map []) (.integer 0) (.integer 64) =
      .ok (.tuple #[.atom "ok", bin emptyDictBody]) := by
    rw [Elixir.Cordial.Wire.XPC.«encode_value/3».eq_def]
    simp only [Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.tryWith,
      Erlang.erlang.«is_integer/1», Erlang.erlang.«is_list/1», Erlang.erlang.«is_map/1»,
      Erlang.erlang.«is_map_key/2», Erlang.maps.«to_list/1», Lynx.Term.mapLookup,
      bind, Except.bind, pure, Except.pure]
    have hdict : Elixir.Cordial.Wire.XPC.«encode_dict/5» Lynx.Term.nil (.integer 1) (.integer 64)
        (.integer 0) (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) =
        .ok (.tuple #[.atom "ok", bin emptyDictBody]) := by
      rw [Elixir.Cordial.Wire.XPC.«encode_dict/5».eq_def]
      simp [ByteArray.size, integerSegment_tag_dict, integerSegment_u32_4, integerSegment_u32_0,
        binarySegment_aligned, append_bytes, emptyDictBody, bin]
    simp [hdict]
  exact encode_object_of_val (.map []) emptyDictBody hval (by decide)

private theorem decode_empty_dict_obj :
    Elixir.Cordial.Wire.XPC.«decode_object/3» (bin emptyDictPayload) (.integer 16777216) (.integer 64) =
      .ok (.tuple #[.atom "ok", .map []]) := by
  have hval : Elixir.Cordial.Wire.XPC.«decode_value/3» (bin emptyDictBody)
      (.integer 0) (.integer 64) = .ok (.tuple #[.atom "ok", .map [], bin []]) := by
    have hstep : Elixir.Cordial.Wire.XPC.«decode_value/3»
        (bin (u32Bytes 61440 ++ (u32Bytes 4 ++ u32Bytes 0))) (.integer 0) (.integer 64) =
        Elixir.Cordial.Wire.XPC.«decode_by_type/4» (.integer 61440) (bin (u32Bytes 4 ++ u32Bytes 0))
          (.integer 0) (.integer 64) := decode_value_step 61440 (by decide) _ 64 (by decide)
    change Elixir.Cordial.Wire.XPC.«decode_value/3» (bin (u32Bytes 61440 ++ (u32Bytes 4 ++ u32Bytes 0)))
        (.integer 0) (.integer 64) = _
    rw [hstep, Elixir.Cordial.Wire.XPC.«decode_by_type/4».eq_def]
    change Elixir.Cordial.Wire.XPC.«decode_dict_field/3» (bin (u32Bytes 4 ++ u32Bytes 0))
        (.integer 0) (.integer 64) = _
    have hm3 : matchInteger (bin (u32Bytes 4 ++ u32Bytes 0)) (.integer 32) 1 Bool.false Bool.true =
        some (.integer 4, bin (u32Bytes 0)) := matchInteger_u32_little 4 (by decide) (u32Bytes 0)
    have hm4 : matchInteger (bin (u32Bytes 0)) (.integer 32) 1 Bool.false Bool.true =
        some (.integer 0, bin []) := by
      have h := matchInteger_u32_little 0 (by decide) []
      simpa using h
    have hmt := matchTail_aligned []
    have hmb : matchBinary (bin []) (.integer 0) 8 = some (bin [], bin []) :=
      matchBinary_prefix [] 0 (by decide)
    have hd0 : Elixir.Cordial.Wire.XPC.«decode_dict/5» (.integer 0) (bin []) (.integer 1) (.integer 64) (.map []) =
        .ok (.tuple #[.atom "ok", .map [], bin []]) := by
      rw [Elixir.Cordial.Wire.XPC.«decode_dict/5».eq_def]; rfl
    rw [Elixir.Cordial.Wire.XPC.«decode_dict_field/3».eq_def]
    simp [hm3, hm4, hmt, extract, Elixir.Cordial.Wire.XPC.«slice_container/4», hmb,
      hd0, Elixir.Cordial.Wire.XPC.«finish_container/2»]
    simp [bin_nil]
  exact decode_object_of_val emptyDictBody (.map []) hval (by decide)

private theorem xpc_empty_dict_pair (mid : Nat) (hidmax : (mid : Int) ≤ 18446744073709551615) :
    ∃ w : Lynx.Term,
      Elixir.Cordial.Wire.XPC.«encode_message/3» (.map []) (.integer mid) Lynx.Term.nil =
        .ok (.tuple #[.atom "ok", w]) ∧
      Elixir.Cordial.Wire.XPC.«decode_message/1» w =
        .ok (.tuple #[.atom "ok",
          .map [(.atom "id", .integer mid), (.atom "flags", .integer 1), (.atom "body", .map [])]]) := by
  have hmid_lt : mid < 2 ^ 64 := by omega
  let wire : List UInt8 := wrapMagicBytes ++ (u32Bytes 1 ++ (u64Bytes 20 ++ (u64Bytes mid ++ emptyDictPayload)))
  have hwire_len : wire.length = 44 := by
    simp [wire, wrapMagicBytes, u32Bytes, u64Bytes, emptyDictPayload, emptyDictBody, objMagicBytes, objVerBytes]
  refine ⟨bin wire, ?_, ?_⟩
  · have hmap0 : Erlang.erlang.«map_size/1» (.map []) = .ok (.integer 0) := rfl
    have hbor : Erlang.erlang.«bor/2» (.integer 1) (.integer 0) = .ok (.integer 1) := rfl
    simp [Elixir.Cordial.Wire.XPC.«encode_message/3», Elixir.Cordial.Wire.XPC.«encode_message/4»,
      Elixir.Cordial.Wire.XPC.«resolve_flags/2», Elixir.Cordial.Wire.XPC.«reduce_flags/2»,
      Elixir.Cordial.Wire.XPC.«data_payload?/1», Elixir.Cordial.Wire.XPC.«encode_wrapper/4»,
      encode_empty_dict_obj, show emptyDictPayload.length = 20 from rfl, hmap0, hbor,
      hidmax, integerSegment_wrapMagic, integerSegment_u32_1, integerSegment_u64_20,
      integerSegment_u64_little, binarySegment_bin, append_bin, wire]
  · have hmb : matchBinary (bin emptyDictPayload) (.integer 20) 8 = some (bin emptyDictPayload, bin []) := by
      have h : matchBinary (bin emptyDictPayload) (.integer 20) 8 =
          some (bin (emptyDictPayload.take 20), bin (emptyDictPayload.drop 20)) :=
        matchBinary_prefix emptyDictPayload 20 (by decide)
      have htake : emptyDictPayload.take 20 = emptyDictPayload := rfl
      have hdrop : emptyDictPayload.drop 20 = [] := rfl
      rw [htake, hdrop] at h
      exact h
    have hmt2 := matchTail_aligned []
    have htake : Elixir.Cordial.Wire.XPC.«take_message/2» (bin wire) (.integer 16777216) =
        .ok (.tuple #[.atom "ok",
          .map [(.atom "id", .integer mid), (.atom "flags", .integer 1), (.atom "body", .map [])],
          bin []]) := by
      have h := take_wrapper_header 1 20 mid emptyDictPayload 16777216 (by decide) (by decide) hmid_lt
        (by decide) (by decide) (Or.inr (by decide)) (by decide)
      dsimp only [wire]
      rw [h]
      simp [Elixir.Cordial.Wire.XPC.«decode_wrapper_body/5», hmb, hmt2, extract, decode_empty_dict_obj]
    exact decode_message_of_take (bin wire) _ (is_binary_bin wire) htake

theorem xpc_empty_dict_control_roundtrip (msg_id : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«xpc_empty_dict_control_roundtrip:requires/1»
        msg_id = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«xpc_empty_dict_control_roundtrip:ensures/1»
        msg_id = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_empty_dict_control_roundtrip:requires/1»] at requires
  rcases requires with ⟨⟨hid_int, hid0⟩, hidmax⟩
  cases msg_id <;> simp [Erlang.erlang.«is_integer/1»] at hid_int
  rename_i mid_i
  simp at hid0 hidmax
  obtain ⟨mid, rfl⟩ := Int.eq_ofNat_of_zero_le hid0
  obtain ⟨w, henc, hdec⟩ := xpc_empty_dict_pair mid hidmax
  unfold Elixir.Cordial.HTTP2XPCLawsTest.«xpc_empty_dict_control_roundtrip:ensures/1»
  rw [henc]
  simp only [bind, Except.bind, pure, Except.pure, hdec, Erlang.erlang.«=:=/2_self»]

/-! Law 3: xpc_null_roundtrip -/

theorem xpc_null_roundtrip (max_body_size max_depth : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«xpc_null_roundtrip:requires/2»
        max_body_size max_depth = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«xpc_null_roundtrip:ensures/2»
        max_body_size max_depth = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_null_roundtrip:requires/2»] at requires
  rcases requires with ⟨⟨⟨hm_i, hm12⟩, hd_i⟩, hd0⟩
  cases max_body_size <;> simp [Erlang.erlang.«is_integer/1»] at hm_i
  rename_i m
  cases max_depth <;> simp [Erlang.erlang.«is_integer/1»] at hd_i
  rename_i d
  simp at hm12 hd0
  have hlen4 : (u32Bytes 4096).length = 4 := rfl
  have hwire_len : (objMagicBytes ++ (objVerBytes ++ u32Bytes 4096)).length = 12 := by
    simp [objMagicBytes, objVerBytes, u32Bytes]
  have henc_val : Elixir.Cordial.Wire.XPC.«encode_value/3» (.atom "nil") (.integer 0) (.integer d) =
      .ok (.tuple #[.atom "ok", bin (u32Bytes 4096)]) := by
    rw [Elixir.Cordial.Wire.XPC.«encode_value/3».eq_def]
    simp [show ¬ ((0 : Int) > d) by omega, bin, u32Bytes]
  have henc : Elixir.Cordial.Wire.XPC.«encode_object/3» (.atom "nil") (.integer m) (.integer d) =
      .ok (.tuple #[.atom "ok", bin (objMagicBytes ++ (objVerBytes ++ u32Bytes 4096))]) := by
    simp [Elixir.Cordial.Wire.XPC.«encode_object/3», henc_val, hlen4,
      show (0 : Int) ≤ m by omega, hd0, show ¬ (m < 12) by omega,
      integerSegment_objMagic, integerSegment_objVer, binarySegment_bin, append_bin]
  have hdec_val : Elixir.Cordial.Wire.XPC.«decode_value/3» (bin (u32Bytes 4096))
      (.integer 0) (.integer d) = .ok (.tuple #[.atom "ok", .atom "nil", bin []]) := by
    have hstep := decode_value_step 4096 (by decide) [] d hd0
    have happ : u32Bytes 4096 ++ [] = u32Bytes 4096 := List.append_nil _
    rw [happ] at hstep
    rw [hstep, Elixir.Cordial.Wire.XPC.«decode_by_type/4».eq_def]
    simp
  have hm0 := matchInteger_objMagic (objVerBytes ++ u32Bytes 4096)
  have hm1 := matchInteger_objVer (u32Bytes 4096)
  have hmt := matchTail_aligned (u32Bytes 4096)
  have hdec : Elixir.Cordial.Wire.XPC.«decode_object/3»
      (bin (objMagicBytes ++ (objVerBytes ++ u32Bytes 4096))) (.integer m) (.integer d) =
      .ok (.tuple #[.atom "ok", .atom "nil"]) := by
    simp [Elixir.Cordial.Wire.XPC.«decode_object/3», Elixir.Cordial.Wire.XPC.«decode_object_header/2»,
      hwire_len, show (0 : Int) ≤ m by omega, hd0, show ¬ (m < 12) by omega,
      hm0, hm1, hmt, extract, hdec_val, bin_nil]
  unfold Elixir.Cordial.HTTP2XPCLawsTest.«xpc_null_roundtrip:ensures/2»
  rw [henc]
  simp only [bind, Except.bind, hdec, Erlang.erlang.«=:=/2_self»]

/-! Law 4: xpc_bool_roundtrip -/

theorem xpc_bool_roundtrip (value : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«xpc_bool_roundtrip:requires/1»
        value = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«xpc_bool_roundtrip:ensures/1»
        value = .ok Lynx.Term.true := by
  have hbool : value = .atom "true" ∨ value = .atom "false" := by
    cases value <;> simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_bool_roundtrip:requires/1»,
      Erlang.erlang.«is_boolean/1»] at requires
    rename_i s
    by_cases h1 : s = "true"
    · left; simp [h1]
    · right
      by_cases h2 : s = "false"
      · simp [h2]
      · simp [h1, h2] at requires
  rcases hbool with rfl | rfl
  · have hval : Elixir.Cordial.Wire.XPC.«encode_value/3» (.atom "true") (.integer 0) (.integer 64) =
        .ok (.tuple #[.atom "ok", bin (u32Bytes 8192 ++ [1, 0, 0, 0])]) := by
      rw [Elixir.Cordial.Wire.XPC.«encode_value/3».eq_def]; simp [bin, u32Bytes]
    have henc := encode_object_of_val (.atom "true") (u32Bytes 8192 ++ [1, 0, 0, 0]) hval (by decide)
    have hdec_val : Elixir.Cordial.Wire.XPC.«decode_value/3» (bin (u32Bytes 8192 ++ [1, 0, 0, 0]))
        (.integer 0) (.integer 64) = .ok (.tuple #[.atom "ok", .atom "true", bin []]) := by
      have hmt0 : matchTail (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.atom "all") 8 = Bool.true := rfl
      rw [decode_value_step 8192 (by decide) [1, 0, 0, 0] 64 (by decide),
        Elixir.Cordial.Wire.XPC.«decode_by_type/4».eq_def]
      simp [Elixir.Cordial.Wire.XPC.«decode_bool/1», bin, extract, matchInteger_byte, hmt0]
    have hdec := decode_object_of_val (u32Bytes 8192 ++ [1, 0, 0, 0]) (.atom "true") hdec_val (by decide)
    simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_bool_roundtrip:ensures/1», henc, hdec]
  · have hval : Elixir.Cordial.Wire.XPC.«encode_value/3» (.atom "false") (.integer 0) (.integer 64) =
        .ok (.tuple #[.atom "ok", bin (u32Bytes 8192 ++ [0, 0, 0, 0])]) := by
      rw [Elixir.Cordial.Wire.XPC.«encode_value/3».eq_def]; simp [bin, u32Bytes]
    have henc := encode_object_of_val (.atom "false") (u32Bytes 8192 ++ [0, 0, 0, 0]) hval (by decide)
    have hdec_val : Elixir.Cordial.Wire.XPC.«decode_value/3» (bin (u32Bytes 8192 ++ [0, 0, 0, 0]))
        (.integer 0) (.integer 64) = .ok (.tuple #[.atom "ok", .atom "false", bin []]) := by
      have hmt0 : matchTail (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.atom "all") 8 = Bool.true := rfl
      rw [decode_value_step 8192 (by decide) [0, 0, 0, 0] 64 (by decide),
        Elixir.Cordial.Wire.XPC.«decode_by_type/4».eq_def]
      simp [Elixir.Cordial.Wire.XPC.«decode_bool/1», bin, extract, matchInteger_byte, hmt0]
    have hdec := decode_object_of_val (u32Bytes 8192 ++ [0, 0, 0, 0]) (.atom "false") hdec_val (by decide)
    simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_bool_roundtrip:ensures/1», henc, hdec]

/-! Law 4: xpc_i64_roundtrip -/

theorem xpc_i64_roundtrip (value : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«xpc_i64_roundtrip:requires/1»
        value = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«xpc_i64_roundtrip:ensures/1»
        value = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_i64_roundtrip:requires/1»] at requires
  rcases requires with ⟨⟨hint, hlo⟩, hhi⟩
  cases value <;> simp [Erlang.erlang.«is_integer/1»] at hint
  rename_i n
  simp at hlo hhi
  let u : Nat := (n % (2 ^ 64 : Int)).toNat
  have henc_val : Elixir.Cordial.Wire.XPC.«encode_value/3» (.integer n) (.integer 0) (.integer 64) =
      .ok (.tuple #[.atom "ok", bin (u32Bytes 12288 ++ u64Bytes u)]) := by
    rw [Elixir.Cordial.Wire.XPC.«encode_value/3».eq_def]
    simp [hlo, hhi, integerSegment_tag_i64, integerSegment_i64_little n hlo hhi, append_bin, u]
  have henc := encode_object_of_val (.integer n) (u32Bytes 12288 ++ u64Bytes u) henc_val
    (by simp [u32Bytes, u64Bytes])
  have hdec_val : Elixir.Cordial.Wire.XPC.«decode_value/3» (bin (u32Bytes 12288 ++ u64Bytes u))
      (.integer 0) (.integer 64) = .ok (.tuple #[.atom "ok", .integer n, bin []]) := by
    have hm3 : matchInteger (bin (u64Bytes u ++ [])) (.integer 64) 1 Bool.true Bool.true =
        some (.integer n, bin []) := matchInteger_i64_little n hlo hhi []
    have hmt2 := matchTail_aligned []
    have hu_app : u64Bytes u ++ [] = u64Bytes u := List.append_nil _
    rw [hu_app] at hm3
    rw [decode_value_step 12288 (by decide) (u64Bytes u) 64 (by decide),
      Elixir.Cordial.Wire.XPC.«decode_by_type/4».eq_def]
    simp [Elixir.Cordial.Wire.XPC.«decode_i64/1», hm3, hmt2, extract]
  have hdec := decode_object_of_val (u32Bytes 12288 ++ u64Bytes u) (.integer n) hdec_val
    (by simp [u32Bytes, u64Bytes])
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_i64_roundtrip:ensures/1», henc, hdec]

/-! Law 5: xpc_u64_roundtrip -/

theorem xpc_u64_roundtrip (value : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«xpc_u64_roundtrip:requires/1»
        value = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«xpc_u64_roundtrip:ensures/1»
        value = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_u64_roundtrip:requires/1»] at requires
  rcases requires with ⟨⟨hint, hlo⟩, hhi⟩
  cases value <;> simp [Erlang.erlang.«is_integer/1»] at hint
  rename_i n_i
  simp at hlo hhi
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hlo
  have hn_lt : n < 2 ^ 64 := by omega
  have henc_val :
      Elixir.Cordial.Wire.XPC.«encode_value/3» (.tuple #[.atom "unsigned", .integer n]) (.integer 0) (.integer 64) =
        .ok (.tuple #[.atom "ok", bin (u32Bytes 16384 ++ u64Bytes n)]) := by
    rw [Elixir.Cordial.Wire.XPC.«encode_value/3».eq_def]
    simp [hhi, integerSegment_tag_u64, integerSegment_u64_little, append_bin]
  have henc := encode_object_of_val (.tuple #[.atom "unsigned", .integer n])
    (u32Bytes 16384 ++ u64Bytes n) henc_val (by simp [u32Bytes, u64Bytes])
  have hdec_val : Elixir.Cordial.Wire.XPC.«decode_value/3» (bin (u32Bytes 16384 ++ u64Bytes n))
      (.integer 0) (.integer 64) = .ok (.tuple #[.atom "ok", .tuple #[.atom "unsigned", .integer n], bin []]) := by
    have hm3 := matchInteger_u64_little n hn_lt []
    have hmt2 := matchTail_aligned []
    have hn_app : u64Bytes n ++ [] = u64Bytes n := List.append_nil _
    rw [hn_app] at hm3
    rw [decode_value_step 16384 (by decide) (u64Bytes n) 64 (by decide),
      Elixir.Cordial.Wire.XPC.«decode_by_type/4».eq_def]
    simp [Elixir.Cordial.Wire.XPC.«decode_u64/1», hm3, hmt2, extract]
  have hdec := decode_object_of_val (u32Bytes 16384 ++ u64Bytes n)
    (.tuple #[.atom "unsigned", .integer n]) hdec_val (by simp [u32Bytes, u64Bytes])
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_u64_roundtrip:ensures/1», henc, hdec]

/-! Law 6: xpc_date_roundtrip -/

theorem xpc_date_roundtrip (ns : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«xpc_date_roundtrip:requires/1»
        ns = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«xpc_date_roundtrip:ensures/1»
        ns = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_date_roundtrip:requires/1»] at requires
  rcases requires with ⟨⟨hint, hlo⟩, hhi⟩
  cases ns <;> simp [Erlang.erlang.«is_integer/1»] at hint
  rename_i n
  simp at hlo hhi
  let u : Nat := (n % (2 ^ 64 : Int)).toNat
  have henc_val :
      Elixir.Cordial.Wire.XPC.«encode_value/3» (.tuple #[.atom "date", .integer n]) (.integer 0) (.integer 64) =
        .ok (.tuple #[.atom "ok", bin (u32Bytes 28672 ++ u64Bytes u)]) := by
    rw [Elixir.Cordial.Wire.XPC.«encode_value/3».eq_def]
    simp [hlo, hhi, integerSegment_tag_date, integerSegment_i64_little n hlo hhi, append_bin, u]
  have henc := encode_object_of_val (.tuple #[.atom "date", .integer n])
    (u32Bytes 28672 ++ u64Bytes u) henc_val (by simp [u32Bytes, u64Bytes])
  have hdec_val : Elixir.Cordial.Wire.XPC.«decode_value/3» (bin (u32Bytes 28672 ++ u64Bytes u))
      (.integer 0) (.integer 64) = .ok (.tuple #[.atom "ok", .tuple #[.atom "date", .integer n], bin []]) := by
    have hm3 : matchInteger (bin (u64Bytes u ++ [])) (.integer 64) 1 Bool.true Bool.true =
        some (.integer n, bin []) := matchInteger_i64_little n hlo hhi []
    have hmt2 := matchTail_aligned []
    have hu_app : u64Bytes u ++ [] = u64Bytes u := List.append_nil _
    rw [hu_app] at hm3
    rw [decode_value_step 28672 (by decide) (u64Bytes u) 64 (by decide),
      Elixir.Cordial.Wire.XPC.«decode_by_type/4».eq_def]
    simp [Elixir.Cordial.Wire.XPC.«decode_date/1», hm3, hmt2, extract]
  have hdec := decode_object_of_val (u32Bytes 28672 ++ u64Bytes u)
    (.tuple #[.atom "date", .integer n]) hdec_val (by simp [u32Bytes, u64Bytes])
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_date_roundtrip:ensures/1», henc, hdec]

/-! Law 7: xpc_uuid_roundtrip -/

theorem xpc_uuid_roundtrip (bytes : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«xpc_uuid_roundtrip:requires/1»
        bytes = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«xpc_uuid_roundtrip:ensures/1»
        bytes = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_uuid_roundtrip:requires/1»] at requires
  rcases requires with ⟨hbin, hsz⟩
  cases bytes <;> simp [Erlang.erlang.«is_binary/1»] at hbin
  rename_i bbytes btrail bvalid
  have hbt0 : btrail = 0 := by
    rcases btrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hbin
  subst hbt0
  rcases bbytes with ⟨⟨bs⟩⟩
  have hbs_len : bs.length = 16 := by
    simp [ByteArray.size] at hsz
    omega
  have hmt_uuid : matchTail (bin bs) (.integer 16) 8 = Bool.true := by
    have h := matchTail_size bs; rw [hbs_len] at h; exact h
  have henc_val :
      Elixir.Cordial.Wire.XPC.«encode_value/3» (.tuple #[.atom "uuid", bin bs]) (.integer 0) (.integer 64) =
        .ok (.tuple #[.atom "ok", bin (u32Bytes 40960 ++ bs)]) := by
    rw [Elixir.Cordial.Wire.XPC.«encode_value/3».eq_def]
    simp [hmt_uuid, integerSegment_tag_uuid, binarySegment_bin, append_bin]
  have henc := encode_object_of_val (.tuple #[.atom "uuid", bin bs])
    (u32Bytes 40960 ++ bs) henc_val (by simp [u32Bytes, hbs_len])
  have hdec_val : Elixir.Cordial.Wire.XPC.«decode_value/3» (bin (u32Bytes 40960 ++ bs))
      (.integer 0) (.integer 64) = .ok (.tuple #[.atom "ok", .tuple #[.atom "uuid", bin bs], bin []]) := by
    have hmb : matchBinary (bin bs) (.integer 16) 8 = some (bin bs, bin []) := by
      have h : matchBinary (bin bs) (.integer 16) 8 = some (bin (bs.take 16), bin (bs.drop 16)) :=
        matchBinary_prefix bs 16 (by omega)
      rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega)] at h
      exact h
    have hmt2 := matchTail_aligned []
    rw [decode_value_step 40960 (by decide) bs 64 (by decide),
      Elixir.Cordial.Wire.XPC.«decode_by_type/4».eq_def]
    simp [Elixir.Cordial.Wire.XPC.«decode_uuid/1», hmb, hmt2, extract]
  have hdec := decode_object_of_val (u32Bytes 40960 ++ bs)
    (.tuple #[.atom "uuid", bin bs]) hdec_val (by simp [u32Bytes, hbs_len])
  change (do
    let lynxGenerated0 ← Elixir.Cordial.Wire.XPC.«encode_object/1» (.tuple #[.atom "uuid", bin bs])
    match lynxGenerated0 with
    | Lynx.Term.tuple ⟨[.atom "ok", v]⟩ => do
      let r ← Elixir.Cordial.Wire.XPC.«decode_object/1» v
      Erlang.erlang.«=:=/2» r (.tuple #[.atom "ok", .tuple #[.atom "uuid", bin bs]])
    | _ => pure (.atom "false")) = .ok Lynx.Term.true
  simp [henc, hdec]

/-! Law 8: xpc_data_roundtrip -/

theorem xpc_data_roundtrip (bytes : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«xpc_data_roundtrip:requires/1»
        bytes = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«xpc_data_roundtrip:ensures/1»
        bytes = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_data_roundtrip:requires/1»] at requires
  rcases requires with ⟨hbin, hle⟩
  cases bytes <;> simp [Erlang.erlang.«is_binary/1»] at hbin
  rename_i bbytes btrail bvalid
  have hbt0 : btrail = 0 := by
    rcases btrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hbin
  subst hbt0
  rcases bbytes with ⟨⟨bs⟩⟩
  have hbs_le : bs.length ≤ 16777196 := by
    simp [ByteArray.size] at hle
    omega
  let p := padLen bs.length
  let pb := padBytes bs.length
  have hpb_len : pb.length = p := padBytes_length bs.length
  have hp_le : p ≤ 3 := by dsimp [p, padLen]; omega
  let body : List UInt8 := u32Bytes 32768 ++ (u32Bytes bs.length ++ (bs ++ pb))
  have hbody_len : body.length = 8 + bs.length + p := by
    simp [body, u32Bytes, hpb_len]; omega
  have henc_val :
      Elixir.Cordial.Wire.XPC.«encode_value/3» (.tuple #[.atom "data", .bitstring ⟨bs.toArray⟩ 0 (valid_aligned _)])
        (.integer 0) (.integer 64) = .ok (.tuple #[.atom "ok", bin body]) := by
    rw [Elixir.Cordial.Wire.XPC.«encode_value/3».eq_def]
    simp [ByteArray.size, show ¬ ((bs.length : Int) > 4294967295) by omega,
      padding_nat, zero_pad_nat, integerSegment_tag_data, integerSegment_u32_little,
      binarySegment_aligned, append_bytes, body, pb, bin]
  have henc := encode_object_of_val (.tuple #[.atom "data", bin bs]) body henc_val (by omega)
  have hdec_val : Elixir.Cordial.Wire.XPC.«decode_value/3» (bin body)
      (.integer 0) (.integer 64) = .ok (.tuple #[.atom "ok", .tuple #[.atom "data", bin bs], bin []]) := by
    have hm3 := matchInteger_u32_little bs.length (by omega) (bs ++ pb)
    have hmt2 := matchTail_aligned (bs ++ pb)
    have hmb1 : matchBinary (bin (bs ++ pb)) (.integer bs.length) 8 = some (bin bs, bin pb) := by
      have h := matchBinary_prefix (bs ++ pb) bs.length (by simp)
      simpa using h
    have hmb2 : matchBinary (bin pb) (.integer p) 8 = some (bin pb, bin []) := by
      have h := matchBinary_prefix pb p (by omega)
      rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega)] at h
      exact h
    have hmt3 := matchTail_aligned []
    dsimp only [body]
    rw [decode_value_step 32768 (by decide) (u32Bytes bs.length ++ (bs ++ pb)) 64 (by decide),
      Elixir.Cordial.Wire.XPC.«decode_by_type/4».eq_def]
    simp [Elixir.Cordial.Wire.XPC.«decode_data/1», hm3, hmt2, padding_nat,
      hmb1, hmb2, hmt3, extract, hpb_len, p]
  have hdec := decode_object_of_val body (.tuple #[.atom "data", bin bs]) hdec_val (by omega)
  change (do
    let lynxGenerated0 ← Elixir.Cordial.Wire.XPC.«encode_object/1» (.tuple #[.atom "data", bin bs])
    match lynxGenerated0 with
    | Lynx.Term.tuple ⟨[.atom "ok", v]⟩ => do
      let r ← Elixir.Cordial.Wire.XPC.«decode_object/1» v
      Erlang.erlang.«=:=/2» r (.tuple #[.atom "ok", .tuple #[.atom "data", bin bs]])
    | _ => pure (.atom "false")) = .ok Lynx.Term.true
  simp [henc, hdec]

/-! Law 9: xpc_take_message_incomplete_header -/

theorem xpc_take_message_incomplete_header (buf max_body_size : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«xpc_take_message_incomplete_header:requires/2»
        buf max_body_size = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«xpc_take_message_incomplete_header:ensures/2»
        buf max_body_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_take_message_incomplete_header:requires/2»] at requires
  rcases requires with ⟨⟨⟨hbin, hlt⟩, hint⟩, hge⟩
  cases buf <;> simp [Erlang.erlang.«is_binary/1»] at hbin
  rename_i bbytes btrail bvalid
  have hbt0 : btrail = 0 := by
    rcases btrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hbin
  subst hbt0
  cases max_body_size <;> simp [Erlang.erlang.«is_integer/1»] at hint
  rename_i m
  simp at hlt hge
  rcases bbytes with ⟨⟨bs⟩⟩
  have hlen : (bs.length : Int) < 24 := by
    simp [ByteArray.size] at hlt
    omega
  change (do
    let r ← Elixir.Cordial.Wire.XPC.«take_message/2» (bin bs) (.integer m)
    Erlang.erlang.«=:=/2» r (.tuple #[.atom "more", bin bs])) = .ok Lynx.Term.true
  simp [Elixir.Cordial.Wire.XPC.«take_message/2», hlen, hge]

/-! Law 10: xpc_take_message_incomplete_body -/

theorem xpc_take_message_incomplete_body (flags body_len msg_id partial_body max_body_size : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«xpc_take_message_incomplete_body:requires/5»
        flags body_len msg_id partial_body max_body_size = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«xpc_take_message_incomplete_body:ensures/5»
        flags body_len msg_id partial_body max_body_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_take_message_incomplete_body:requires/5»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfl_i, hfl0⟩, hflmax⟩, hbl_i⟩, hbl8⟩, hblmax⟩, hid_i⟩, hid0⟩, hidmax⟩, hp_bin⟩, hm_i⟩, hle_m⟩, hlt_bl⟩
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hfl_i
  rename_i fl_i
  cases body_len <;> simp [Erlang.erlang.«is_integer/1»] at hbl_i
  rename_i bl_i
  cases msg_id <;> simp [Erlang.erlang.«is_integer/1»] at hid_i
  rename_i id_i
  cases partial_body <;> simp [Erlang.erlang.«is_binary/1»] at hp_bin
  rename_i pbytes ptrail pvalid
  have hpt0 : ptrail = 0 := by
    rcases ptrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hp_bin
  subst hpt0
  cases max_body_size <;> simp [Erlang.erlang.«is_integer/1»] at hm_i
  rename_i m
  simp at hfl0 hflmax hbl8 hblmax hid0 hidmax hle_m hlt_bl
  obtain ⟨fl, rfl⟩ := Int.eq_ofNat_of_zero_le hfl0
  obtain ⟨bl, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : Int) ≤ bl_i by omega)
  obtain ⟨mid, rfl⟩ := Int.eq_ofNat_of_zero_le hid0
  rcases pbytes with ⟨⟨ps⟩⟩
  have hps_lt : ps.length < bl := by
    simp [ByteArray.size] at hlt_bl
    omega
  let wire : List UInt8 := wrapMagicBytes ++ (u32Bytes fl ++ (u64Bytes bl ++ (u64Bytes mid ++ ps)))
  have hwire_len : wire.length = 24 + ps.length := by
    simp [wire, wrapMagicBytes, u32Bytes, u64Bytes]; omega
  have hbuild :
      Except.bind (integerSegment (.integer 699403154) (.integer 32) 1 Bool.true) (fun s0 =>
        Except.bind (Except.bind (integerSegment (.integer fl) (.integer 32) 1 Bool.true) (fun s1 =>
          Except.bind (Except.bind (integerSegment (.integer bl) (.integer 64) 1 Bool.true) (fun s2 =>
            Except.bind (Except.bind (integerSegment (.integer mid) (.integer 64) 1 Bool.true) (fun s3 =>
              Except.bind (binarySegment (bin ps) (.atom "all") 8) (fun t => append s3 t)))
              (fun t => append s2 t)))
            (fun t => append s1 t)))
          (fun t => append s0 t)) = .ok (bin wire) := by
    simp [integerSegment_wrapMagic, integerSegment_u32_little, integerSegment_u64_little,
      binarySegment_bin, append_bin, wire]
  have hm0 := matchInteger_wrapMagic (u32Bytes fl ++ (u64Bytes bl ++ (u64Bytes mid ++ ps)))
  have hm1 := matchInteger_u32_little fl (by omega) (u64Bytes bl ++ (u64Bytes mid ++ ps))
  have hm2 := matchInteger_u64_little bl (by omega) (u64Bytes mid ++ ps)
  have hm3 := matchInteger_u64_little mid (by omega) ps
  have hmt := matchTail_aligned ps
  have htake : Elixir.Cordial.Wire.XPC.«take_message/2» (bin wire) (.integer m) =
      .ok (.tuple #[.atom "more", bin wire]) := by
    rw [take_message_ge24 wire m (by omega) (by omega)]
    dsimp only [wire]
    simp [Elixir.Cordial.Wire.XPC.«take_wrapper_message/2»,
      hm0, hm1, hm2, hm3, hmt, extract,
      show ¬ ((bl : Int) > m) by omega,
      show ¬ ((bl : Int) < 8) by omega,
      show (ps.length : Int) < (bl : Int) by omega]
  change (do
    let v ← Except.bind (integerSegment (.integer 699403154) (.integer 32) 1 Bool.true) (fun s0 =>
      Except.bind (Except.bind (integerSegment (.integer fl) (.integer 32) 1 Bool.true) (fun s1 =>
        Except.bind (Except.bind (integerSegment (.integer bl) (.integer 64) 1 Bool.true) (fun s2 =>
          Except.bind (Except.bind (integerSegment (.integer mid) (.integer 64) 1 Bool.true) (fun s3 =>
            Except.bind (binarySegment (bin ps) (.atom "all") 8) (fun t => append s3 t)))
            (fun t => append s2 t)))
          (fun t => append s1 t)))
        (fun t => append s0 t))
    let r ← Elixir.Cordial.Wire.XPC.«take_message/2» v (.integer m)
    Erlang.erlang.«=:=/2» r (.tuple #[.atom "more", v])) = .ok Lynx.Term.true
  simp [hbuild, htake]

/-! Law 11: xpc_take_message_rejects_oversized -/

theorem xpc_take_message_rejects_oversized (flags body_len msg_id partial_body max_body_size : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«xpc_take_message_rejects_oversized:requires/5»
        flags body_len msg_id partial_body max_body_size = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«xpc_take_message_rejects_oversized:ensures/5»
        flags body_len msg_id partial_body max_body_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_take_message_rejects_oversized:requires/5»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfl_i, hfl0⟩, hflmax⟩, hbl_i⟩, hbl0⟩, hblmax⟩, hid_i⟩, hid0⟩, hidmax⟩, hp_bin⟩, hm_i⟩, hm0⟩, hgt⟩
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hfl_i
  rename_i fl_i
  cases body_len <;> simp [Erlang.erlang.«is_integer/1»] at hbl_i
  rename_i bl_i
  cases msg_id <;> simp [Erlang.erlang.«is_integer/1»] at hid_i
  rename_i id_i
  cases partial_body <;> simp [Erlang.erlang.«is_binary/1»] at hp_bin
  rename_i pbytes ptrail pvalid
  have hpt0 : ptrail = 0 := by
    rcases ptrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hp_bin
  subst hpt0
  cases max_body_size <;> simp [Erlang.erlang.«is_integer/1»] at hm_i
  rename_i m
  simp at hfl0 hflmax hbl0 hblmax hid0 hidmax hm0 hgt
  obtain ⟨fl, rfl⟩ := Int.eq_ofNat_of_zero_le hfl0
  obtain ⟨bl, rfl⟩ := Int.eq_ofNat_of_zero_le hbl0
  obtain ⟨mid, rfl⟩ := Int.eq_ofNat_of_zero_le hid0
  rcases pbytes with ⟨⟨ps⟩⟩
  let wire : List UInt8 := wrapMagicBytes ++ (u32Bytes fl ++ (u64Bytes bl ++ (u64Bytes mid ++ ps)))
  have hwire_len : wire.length = 24 + ps.length := by
    simp [wire, wrapMagicBytes, u32Bytes, u64Bytes]; omega
  have hbuild :
      Except.bind (integerSegment (.integer 699403154) (.integer 32) 1 Bool.true) (fun s0 =>
        Except.bind (Except.bind (integerSegment (.integer fl) (.integer 32) 1 Bool.true) (fun s1 =>
          Except.bind (Except.bind (integerSegment (.integer bl) (.integer 64) 1 Bool.true) (fun s2 =>
            Except.bind (Except.bind (integerSegment (.integer mid) (.integer 64) 1 Bool.true) (fun s3 =>
              Except.bind (binarySegment (bin ps) (.atom "all") 8) (fun t => append s3 t)))
              (fun t => append s2 t)))
            (fun t => append s1 t)))
          (fun t => append s0 t)) = .ok (bin wire) := by
    simp [integerSegment_wrapMagic, integerSegment_u32_little, integerSegment_u64_little,
      binarySegment_bin, append_bin, wire]
  have hm0_w := matchInteger_wrapMagic (u32Bytes fl ++ (u64Bytes bl ++ (u64Bytes mid ++ ps)))
  have hm1 := matchInteger_u32_little fl (by omega) (u64Bytes bl ++ (u64Bytes mid ++ ps))
  have hm2 := matchInteger_u64_little bl (by omega) (u64Bytes mid ++ ps)
  have hm3 := matchInteger_u64_little mid (by omega) ps
  have hmt := matchTail_aligned ps
  have htake : Elixir.Cordial.Wire.XPC.«take_message/2» (bin wire) (.integer m) =
      (do
        let e ← Elixir.Cordial.Error.«new/2» (.atom "invalid_frame") (.atom "frame_too_large")
        pure (.tuple #[.atom "error", e])) := by
    rw [take_message_ge24 wire m hm0 (by omega)]
    dsimp only [wire]
    simp [Elixir.Cordial.Wire.XPC.«take_wrapper_message/2»,
      hm0_w, hm1, hm2, hm3, hmt, extract, show (bl : Int) > m by omega]
  change (do
    let v ← Except.bind (integerSegment (.integer 699403154) (.integer 32) 1 Bool.true) (fun s0 =>
      Except.bind (Except.bind (integerSegment (.integer fl) (.integer 32) 1 Bool.true) (fun s1 =>
        Except.bind (Except.bind (integerSegment (.integer bl) (.integer 64) 1 Bool.true) (fun s2 =>
          Except.bind (Except.bind (integerSegment (.integer mid) (.integer 64) 1 Bool.true) (fun s3 =>
            Except.bind (binarySegment (bin ps) (.atom "all") 8) (fun t => append s3 t)))
            (fun t => append s2 t)))
          (fun t => append s1 t)))
        (fun t => append s0 t))
    let r ← Elixir.Cordial.Wire.XPC.«take_message/2» v (.integer m)
    let e ← Elixir.Cordial.Error.«new/2» (.atom "invalid_frame") (.atom "frame_too_large")
    Erlang.erlang.«=:=/2» r (.tuple #[.atom "error", e])) = .ok Lynx.Term.true
  simp [hbuild, htake, Elixir.Cordial.Error.«new/2»]

/-! Law 12: xpc_take_message_rejects_bad_magic -/

theorem xpc_take_message_rejects_bad_magic (magic rest max_body_size : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«xpc_take_message_rejects_bad_magic:requires/3»
        magic rest max_body_size = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«xpc_take_message_rejects_bad_magic:ensures/3»
        magic rest max_body_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_take_message_rejects_bad_magic:requires/3»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨hmag_i, hmag0⟩, hmagmax⟩, hne⟩, hr_bin⟩, hr20⟩, hm_i⟩, hm0⟩
  cases magic <;> simp [Erlang.erlang.«is_integer/1»] at hmag_i
  rename_i mag_i
  cases rest <;> simp [Erlang.erlang.«is_binary/1»] at hr_bin
  rename_i rbytes rtrail rvalid
  have hrt0 : rtrail = 0 := by
    rcases rtrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hr_bin
  subst hrt0
  cases max_body_size <;> simp [Erlang.erlang.«is_integer/1»] at hm_i
  rename_i m
  simp at hmag0 hmagmax hr20 hm0
  obtain ⟨mag, rfl⟩ := Int.eq_ofNat_of_zero_le hmag0
  rcases rbytes with ⟨⟨rs⟩⟩
  have hrs_ge : 20 ≤ rs.length := by
    simp [ByteArray.size] at hr20
    omega
  have hmag_ne : (mag : Int) ≠ 699403154 := by
    intro heq
    have hterm : (Lynx.Term.integer mag) = Lynx.Term.integer 699403154 := congrArg Lynx.Term.integer heq
    rw [hterm] at hne
    simp at hne
  let wire : List UInt8 := u32Bytes mag ++ rs
  have hwire_len : wire.length = 4 + rs.length := by simp [wire, u32Bytes]; omega
  have hbuild :
      Except.bind (integerSegment (.integer mag) (.integer 32) 1 Bool.true) (fun s =>
        Except.bind (binarySegment (bin rs) (.atom "all") 8) (fun t => append s t)) = .ok (bin wire) := by
    simp [integerSegment_u32_little, binarySegment_bin, append_bin, wire]
  have hm_mag := matchInteger_u32_little mag (by omega) rs
  have htake : Elixir.Cordial.Wire.XPC.«take_message/2» (bin wire) (.integer m) =
      (do
        let e ← Elixir.Cordial.Error.«new/2» (.atom "invalid_frame") (.atom "invalid_xpc_header")
        pure (.tuple #[.atom "error", e])) := by
    rw [take_message_ge24 wire m hm0 (by omega)]
    dsimp only [wire]
    simp [Elixir.Cordial.Wire.XPC.«take_wrapper_message/2», hm_mag, extract, hmag_ne]
  change (do
    let v ← Except.bind (integerSegment (.integer mag) (.integer 32) 1 Bool.true) (fun s =>
      Except.bind (binarySegment (bin rs) (.atom "all") 8) (fun t => append s t))
    let r ← Elixir.Cordial.Wire.XPC.«take_message/2» v (.integer m)
    let e ← Elixir.Cordial.Error.«new/2» (.atom "invalid_frame") (.atom "invalid_xpc_header")
    Erlang.erlang.«=:=/2» r (.tuple #[.atom "error", e])) = .ok Lynx.Term.true
  simp [hbuild, htake, Elixir.Cordial.Error.«new/2»]

/-! Law 13: xpc_decode_object_rejects_oversized -/

theorem xpc_decode_object_rejects_oversized (bin_term max_body_size : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«xpc_decode_object_rejects_oversized:requires/2»
        bin_term max_body_size = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«xpc_decode_object_rejects_oversized:ensures/2»
        bin_term max_body_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_decode_object_rejects_oversized:requires/2»] at requires
  rcases requires with ⟨⟨⟨hbin, hint⟩, hm0⟩, hgt⟩
  cases bin_term <;> simp [Erlang.erlang.«is_binary/1»] at hbin
  rename_i bbytes btrail bvalid
  have hbt0 : btrail = 0 := by
    rcases btrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hbin
  subst hbt0
  cases max_body_size <;> simp [Erlang.erlang.«is_integer/1»] at hint
  rename_i m
  simp at hm0 hgt
  rcases bbytes with ⟨⟨bs⟩⟩
  have hlen : m < (bs.length : Int) := by
    simp [ByteArray.size] at hgt
    omega
  change (do
    let r ← Elixir.Cordial.Wire.XPC.«decode_object/2» (bin bs) (.integer m)
    let e ← Elixir.Cordial.Error.«new/2» (.atom "invalid_frame") (.atom "frame_too_large")
    Erlang.erlang.«=:=/2» r (.tuple #[.atom "error", e])) = .ok Lynx.Term.true
  simp [Elixir.Cordial.Wire.XPC.«decode_object/2», Elixir.Cordial.Wire.XPC.«decode_object/3»,
    hm0, hlen, Elixir.Cordial.Error.«new/2»]

/-! Law 14: xpc_decode_object_rejects_trailing -/

theorem xpc_decode_object_rejects_trailing (extra : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«xpc_decode_object_rejects_trailing:requires/1»
        extra = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«xpc_decode_object_rejects_trailing:ensures/1»
        extra = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_decode_object_rejects_trailing:requires/1»] at requires
  rcases requires with ⟨⟨hbin, hpos⟩, hle⟩
  cases extra <;> simp [Erlang.erlang.«is_binary/1»] at hbin
  rename_i ebytes etrail evalid
  have het0 : etrail = 0 := by
    rcases etrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hbin
  subst het0
  rcases ebytes with ⟨⟨es⟩⟩
  simp [ByteArray.size] at hpos hle
  have hes_le : es.length ≤ 16777204 := by omega
  cases es with
  | nil => exact absurd rfl hpos
  | cons b bs =>
    let wire : List UInt8 := objMagicBytes ++ (objVerBytes ++ (u32Bytes 4096 ++ (b :: bs)))
    have hwire_len : wire.length = 12 + (b :: bs).length := by
      simp [wire, objMagicBytes, objVerBytes, u32Bytes]; omega
    have hbuild :
        Except.bind (integerSegment (.integer 1108555586) (.integer 32) 1 Bool.true) (fun s0 =>
          Except.bind (Except.bind (integerSegment (.integer 5) (.integer 32) 1 Bool.true) (fun s1 =>
            Except.bind (Except.bind (integerSegment (.integer 4096) (.integer 32) 1 Bool.true) (fun s2 =>
              Except.bind (binarySegment (bin (b :: bs)) (.atom "all") 8) (fun t => append s2 t)))
              (fun t => append s1 t)))
            (fun t => append s0 t)) = .ok (bin wire) := by
      simp [integerSegment_objMagic, integerSegment_objVer, integerSegment_tag_null,
        binarySegment_bin, append_bin, wire]
    have hdec_val : Elixir.Cordial.Wire.XPC.«decode_value/3» (bin (u32Bytes 4096 ++ (b :: bs)))
        (.integer 0) (.integer 64) = .ok (.tuple #[.atom "ok", .atom "nil", bin (b :: bs)]) := by
      rw [decode_value_step 4096 (by decide) (b :: bs) 64 (by decide),
        Elixir.Cordial.Wire.XPC.«decode_by_type/4».eq_def]
      rfl
    have hdec : Elixir.Cordial.Wire.XPC.«decode_object/1» (bin wire) =
        (do
          let e ← Elixir.Cordial.Error.«new/2» (.atom "invalid_frame") (.atom "trailing_xpc_data")
          pure (.tuple #[.atom "error", e])) := by
      have hm0 := matchInteger_objMagic (objVerBytes ++ (u32Bytes 4096 ++ (b :: bs)))
      have hm1 := matchInteger_objVer (u32Bytes 4096 ++ (b :: bs))
      have hmt0 := matchTail_aligned (u32Bytes 4096 ++ (b :: bs))
      unfold Elixir.Cordial.Wire.XPC.«decode_object/1» Elixir.Cordial.Wire.XPC.«decode_object/3»
        Elixir.Cordial.Wire.XPC.«decode_object_header/2»
      simp only [is_binary_bin, byte_size_bin, hwire_len]
      dsimp only [wire]
      simp [hm0, hm1, hmt0, extract, hdec_val,
        show ¬ (16777216 < 12 + ((bs.length : Int) + 1)) by simp at hes_le; omega,
        show ¬ (12 + ((bs.length : Int) + 1) < 8) by omega]
      simp [bin]
    change (do
      let v ← Except.bind (integerSegment (.integer 1108555586) (.integer 32) 1 Bool.true) (fun s0 =>
        Except.bind (Except.bind (integerSegment (.integer 5) (.integer 32) 1 Bool.true) (fun s1 =>
          Except.bind (Except.bind (integerSegment (.integer 4096) (.integer 32) 1 Bool.true) (fun s2 =>
            Except.bind (binarySegment (bin (b :: bs)) (.atom "all") 8) (fun t => append s2 t)))
            (fun t => append s1 t)))
          (fun t => append s0 t))
      let r ← Elixir.Cordial.Wire.XPC.«decode_object/1» v
      let e ← Elixir.Cordial.Error.«new/2» (.atom "invalid_frame") (.atom "trailing_xpc_data")
      Erlang.erlang.«=:=/2» r (.tuple #[.atom "error", e])) = .ok Lynx.Term.true
    simp [hbuild, hdec, Elixir.Cordial.Error.«new/2»]

/-! Law 15: xpc_decode_object_rejects_bad_container_length -/

theorem xpc_decode_object_rejects_bad_container_length (type_code bad_len count : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«xpc_decode_object_rejects_bad_container_length:requires/3»
        type_code bad_len count = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«xpc_decode_object_rejects_bad_container_length:ensures/3»
        type_code bad_len count = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_decode_object_rejects_bad_container_length:requires/3»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨hmem, hbl_i⟩, hbl0⟩, hblmax⟩, hbad⟩, hc_i⟩, hc0⟩, hcmax⟩
  cases bad_len <;> simp [Erlang.erlang.«is_integer/1»] at hbl_i
  rename_i bl_i
  cases count <;> simp [Erlang.erlang.«is_integer/1»] at hc_i
  rename_i c_i
  simp at hbl0 hblmax hc0 hcmax hbad
  obtain ⟨bl, rfl⟩ := Int.eq_ofNat_of_zero_le hbl0
  obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
  have hty : type_code = .integer 57344 ∨ type_code = .integer 61440 := by
    by_cases h : type_code = .integer 57344
    · exact Or.inl h
    · exact Or.inr (hmem h)
  have htmod : Int.tmod (bl : Int) 4 = ((bl % 4 : Nat) : Int) := rfl
  rw [htmod] at hbad
  have hbad_cond : (bl : Int) < 4 ∨ (bl : Int) % 4 ≠ 0 := by omega
  have hslice_err : ∀ min_item : Lynx.Term,
      Elixir.Cordial.Wire.XPC.«slice_container/4» (.integer bl) (.integer c) min_item (bin []) =
        (do
          let e ← Elixir.Cordial.Error.«new/2» (.atom "invalid_frame") (.atom "invalid_xpc_container_length")
          pure (.tuple #[.atom "error", e])) := by
    intro min_item
    unfold Elixir.Cordial.Wire.XPC.«slice_container/4»
    rcases hbad_cond with hlt4 | hrem
    · simp [hlt4]
    · by_cases hlt4 : (bl : Int) < 4
      · simp [hlt4]
      · simp [hlt4, hrem]
  have hm3 := matchInteger_u32_little bl (by omega) (u32Bytes c)
  have hm4 : matchInteger (bin (u32Bytes c)) (.integer 32) 1 Bool.false Bool.true =
      some (.integer c, bin []) := by
    have h := matchInteger_u32_little c (by omega) []
    simpa using h
  have hmt2 := matchTail_aligned []
  rcases hty with rfl | rfl
  · let body : List UInt8 := u32Bytes 57344 ++ (u32Bytes bl ++ u32Bytes c)
    have hbuild :
        Except.bind (integerSegment (.integer 1108555586) (.integer 32) 1 Bool.true) (fun s0 =>
          Except.bind (Except.bind (integerSegment (.integer 5) (.integer 32) 1 Bool.true) (fun s1 =>
            Except.bind (Except.bind (integerSegment (.integer 57344) (.integer 32) 1 Bool.true) (fun s2 =>
              Except.bind (Except.bind (integerSegment (.integer bl) (.integer 32) 1 Bool.true) (fun s3 =>
                Except.bind (integerSegment (.integer c) (.integer 32) 1 Bool.true) (fun t => append s3 t)))
                (fun t => append s2 t)))
              (fun t => append s1 t)))
            (fun t => append s0 t)) = .ok (bin (objMagicBytes ++ (objVerBytes ++ body))) := by
      simp [integerSegment_objMagic, integerSegment_objVer, integerSegment_tag_array,
        integerSegment_u32_little, append_bin, body]
    have hdec_val : Elixir.Cordial.Wire.XPC.«decode_value/3» (bin body) (.integer 0) (.integer 64) =
        .ok (.tuple #[.atom "error",
          .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
            (.atom "__exception__", .atom "true"),
            (.atom "reason", .atom "invalid_frame"),
            (.atom "detail", .atom "invalid_xpc_container_length")]]) := by
      dsimp only [body]
      rw [decode_value_step 57344 (by decide) (u32Bytes bl ++ u32Bytes c) 64 (by decide),
        Elixir.Cordial.Wire.XPC.«decode_by_type/4».eq_def]
      change Elixir.Cordial.Wire.XPC.«decode_array_field/3» (bin (u32Bytes bl ++ u32Bytes c))
          (.integer 0) (.integer 64) = _
      rw [Elixir.Cordial.Wire.XPC.«decode_array_field/3».eq_def]
      simp [hm3, hm4, hmt2, extract, hslice_err, Elixir.Cordial.Error.«new/2»]
    have hdec := decode_object_err_of_val body _ hdec_val (by simp [body, u32Bytes])
    simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_decode_object_rejects_bad_container_length:ensures/3»,
      hbuild, hdec, Elixir.Cordial.Error.«new/2»]
  · let body : List UInt8 := u32Bytes 61440 ++ (u32Bytes bl ++ u32Bytes c)
    have hbuild :
        Except.bind (integerSegment (.integer 1108555586) (.integer 32) 1 Bool.true) (fun s0 =>
          Except.bind (Except.bind (integerSegment (.integer 5) (.integer 32) 1 Bool.true) (fun s1 =>
            Except.bind (Except.bind (integerSegment (.integer 61440) (.integer 32) 1 Bool.true) (fun s2 =>
              Except.bind (Except.bind (integerSegment (.integer bl) (.integer 32) 1 Bool.true) (fun s3 =>
                Except.bind (integerSegment (.integer c) (.integer 32) 1 Bool.true) (fun t => append s3 t)))
                (fun t => append s2 t)))
              (fun t => append s1 t)))
            (fun t => append s0 t)) = .ok (bin (objMagicBytes ++ (objVerBytes ++ body))) := by
      simp [integerSegment_objMagic, integerSegment_objVer, integerSegment_tag_dict,
        integerSegment_u32_little, append_bin, body]
    have hdec_val : Elixir.Cordial.Wire.XPC.«decode_value/3» (bin body) (.integer 0) (.integer 64) =
        .ok (.tuple #[.atom "error",
          .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
            (.atom "__exception__", .atom "true"),
            (.atom "reason", .atom "invalid_frame"),
            (.atom "detail", .atom "invalid_xpc_container_length")]]) := by
      dsimp only [body]
      rw [decode_value_step 61440 (by decide) (u32Bytes bl ++ u32Bytes c) 64 (by decide),
        Elixir.Cordial.Wire.XPC.«decode_by_type/4».eq_def]
      change Elixir.Cordial.Wire.XPC.«decode_dict_field/3» (bin (u32Bytes bl ++ u32Bytes c))
          (.integer 0) (.integer 64) = _
      rw [Elixir.Cordial.Wire.XPC.«decode_dict_field/3».eq_def]
      simp [hm3, hm4, hmt2, extract, hslice_err, Elixir.Cordial.Error.«new/2»]
    have hdec := decode_object_err_of_val body _ hdec_val (by simp [body, u32Bytes])
    simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_decode_object_rejects_bad_container_length:ensures/3»,
      hbuild, hdec, Elixir.Cordial.Error.«new/2»]

/-! Law 16: xpc_max_depth_rejected -/

private theorem xpc_max_depth_enc (val : Lynx.Term) (m : Int) (hm : 0 ≤ m) :
    Elixir.Cordial.Wire.XPC.«encode_object/3» (Lynx.Term.list [val]) (.integer m) (.integer 0) =
      .ok (.tuple #[.atom "error",
        .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
          (.atom "__exception__", .atom "true"),
          (.atom "reason", .atom "invalid_frame"),
          (.atom "detail", .atom "xpc_max_depth")]]) := by
  have henc_deep : Elixir.Cordial.Wire.XPC.«encode_value/3» val (.integer 1) (.integer 0) =
      .ok (.tuple #[.atom "error",
        .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
          (.atom "__exception__", .atom "true"),
          (.atom "reason", .atom "invalid_frame"),
          (.atom "detail", .atom "xpc_max_depth")]]) := by
    rw [Elixir.Cordial.Wire.XPC.«encode_value/3».eq_def]
    simp [Elixir.Cordial.Error.«new/2»]
  have henc_arr : Elixir.Cordial.Wire.XPC.«encode_array/5» (Lynx.Term.list [val]) (.integer 1) (.integer 0)
      (.integer 0) (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) =
      .ok (.tuple #[.atom "error",
        .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
          (.atom "__exception__", .atom "true"),
          (.atom "reason", .atom "invalid_frame"),
          (.atom "detail", .atom "xpc_max_depth")]]) := by
    rw [Elixir.Cordial.Wire.XPC.«encode_array/5».eq_def]
    simp [henc_deep]
  have henc_val : Elixir.Cordial.Wire.XPC.«encode_value/3» (Lynx.Term.list [val]) (.integer 0) (.integer 0) =
      .ok (.tuple #[.atom "error",
        .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
          (.atom "__exception__", .atom "true"),
          (.atom "reason", .atom "invalid_frame"),
          (.atom "detail", .atom "xpc_max_depth")]]) := by
    rw [Elixir.Cordial.Wire.XPC.«encode_value/3».eq_def]
    simp [Lynx.Term.list, henc_arr]
  simp [Elixir.Cordial.Wire.XPC.«encode_object/3», hm, henc_val]

private theorem decode_object_32 (x : Lynx.Term) (m : Int)
    (hbin : Erlang.erlang.«is_binary/1» x = .ok Lynx.Term.true)
    (hsz : Erlang.erlang.«byte_size/1» x = .ok (.integer 32))
    (hge : 32 ≤ m) :
    Elixir.Cordial.Wire.XPC.«decode_object/3» x (.integer m) (.integer 0) =
      Elixir.Cordial.Wire.XPC.«decode_object_header/2» x (.integer 0) := by
  simp [Elixir.Cordial.Wire.XPC.«decode_object/3», hbin, hsz,
    show (0 : Int) ≤ m by omega, show ¬ (m < 32) by omega]

private theorem xpc_max_depth_dec (m : Int) (hge : 32 ≤ m) :
    Elixir.Cordial.Wire.XPC.«decode_object/3»
      Elixir.Cordial.HTTP2XPCLawsTest.lynx_literal_3fdc7llu (.integer m) (.integer 0) =
      .ok (.tuple #[.atom "error",
        .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
          (.atom "__exception__", .atom "true"),
          (.atom "reason", .atom "invalid_frame"),
          (.atom "detail", .atom "xpc_max_depth")]]) := by
  have hsz : Erlang.erlang.«byte_size/1» Elixir.Cordial.HTTP2XPCLawsTest.lynx_literal_3fdc7llu = .ok (.integer 32) := rfl
  have hbin : Erlang.erlang.«is_binary/1» Elixir.Cordial.HTTP2XPCLawsTest.lynx_literal_3fdc7llu = .ok Lynx.Term.true := rfl
  rw [decode_object_32 _ m hbin hsz hge]
  let inner : List UInt8 := u32Bytes 57344 ++ (u32Bytes 4 ++ u32Bytes 0)
  let body : List UInt8 := u32Bytes 57344 ++ (u32Bytes 16 ++ (u32Bytes 1 ++ inner))
  have hlist : ([66, 55, 19, 66, 5, 0, 0, 0, 0, 224, 0, 0, 16, 0, 0, 0, 1, 0, 0, 0,
      0, 224, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0] : List UInt8) =
      objMagicBytes ++ (objVerBytes ++ body) := by decide
  have hlit : Elixir.Cordial.HTTP2XPCLawsTest.lynx_literal_3fdc7llu =
      bin (objMagicBytes ++ (objVerBytes ++ body)) := by
    rw [← hlist]; rfl
  have hm3 : matchInteger (bin (u32Bytes 16 ++ (u32Bytes 1 ++ inner))) (.integer 32) 1 Bool.false Bool.true =
      some (.integer 16, bin (u32Bytes 1 ++ inner)) := matchInteger_u32_little 16 (by decide) _
  have hm4 : matchInteger (bin (u32Bytes 1 ++ inner)) (.integer 32) 1 Bool.false Bool.true =
      some (.integer 1, bin inner) := matchInteger_u32_little 1 (by decide) _
  have hmt2 := matchTail_aligned inner
  have hmb : matchBinary (bin inner) (.integer 12) 8 = some (bin inner, bin []) := by
    have h : matchBinary (bin inner) (.integer 12) 8 = some (bin (inner.take 12), bin (inner.drop 12)) :=
      matchBinary_prefix inner 12 (by decide)
    have htake : inner.take 12 = inner := by decide
    have hdrop : inner.drop 12 = [] := by decide
    rw [htake, hdrop] at h
    exact h
  have hmt3 := matchTail_aligned []
  have hdec_val : Elixir.Cordial.Wire.XPC.«decode_value/3» (bin body) (.integer 0) (.integer 0) =
      .ok (.tuple #[.atom "error",
        .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
          (.atom "__exception__", .atom "true"),
          (.atom "reason", .atom "invalid_frame"),
          (.atom "detail", .atom "xpc_max_depth")]]) := by
    have hdec_deep : Elixir.Cordial.Wire.XPC.«decode_value/3» (bin inner) (.integer 1) (.integer 0) =
        .ok (.tuple #[.atom "error",
          .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
            (.atom "__exception__", .atom "true"),
            (.atom "reason", .atom "invalid_frame"),
            (.atom "detail", .atom "xpc_max_depth")]]) := by
      rw [Elixir.Cordial.Wire.XPC.«decode_value/3».eq_def]
      simp [Elixir.Cordial.Error.«new/2»]
    have hdec_arr : Elixir.Cordial.Wire.XPC.«decode_array/5» (.integer 1) (bin inner)
        (.integer 1) (.integer 0) Lynx.Term.nil =
        .ok (.tuple #[.atom "error",
          .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
            (.atom "__exception__", .atom "true"),
            (.atom "reason", .atom "invalid_frame"),
            (.atom "detail", .atom "xpc_max_depth")]]) := by
      rw [Elixir.Cordial.Wire.XPC.«decode_array/5».eq_def]
      simp [hdec_deep]
    dsimp only [body]
    rw [decode_value_step 57344 (by decide) (u32Bytes 16 ++ (u32Bytes 1 ++ inner)) 0 (by decide),
      Elixir.Cordial.Wire.XPC.«decode_by_type/4».eq_def]
    change Elixir.Cordial.Wire.XPC.«decode_array_field/3»
        (bin (u32Bytes 16 ++ (u32Bytes 1 ++ inner))) (.integer 0) (.integer 0) = _
    rw [Elixir.Cordial.Wire.XPC.«decode_array_field/3».eq_def]
    simp [hm3, hm4, hmt2, extract, Elixir.Cordial.Wire.XPC.«slice_container/4»,
      hmb, hmt3, show inner.length = 12 from rfl, hdec_arr,
      Elixir.Cordial.Wire.XPC.«finish_container/2», Lynx.Term.getMapKeys]
  rw [hlit]
  exact decode_object_header_err_of_val body 0 _ hdec_val

theorem xpc_max_depth_rejected (val max_body_size : Lynx.Term)
    (requires :
      Elixir.Cordial.HTTP2XPCLawsTest.«xpc_max_depth_rejected:requires/2»
        val max_body_size = .ok Lynx.Term.true) :
    Elixir.Cordial.HTTP2XPCLawsTest.«xpc_max_depth_rejected:ensures/2»
        val max_body_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.HTTP2XPCLawsTest.«xpc_max_depth_rejected:requires/2»] at requires
  rcases requires with ⟨hint, hge⟩
  cases max_body_size <;> simp [Erlang.erlang.«is_integer/1»] at hint
  rename_i m
  simp at hge
  have henc := xpc_max_depth_enc val m (by omega)
  have hdec := xpc_max_depth_dec m hge
  have herr_def : Elixir.Cordial.Error.«new/2» (.atom "invalid_frame") (.atom "xpc_max_depth") =
      .ok (.map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
        (.atom "__exception__", .atom "true"),
        (.atom "reason", .atom "invalid_frame"),
        (.atom "detail", .atom "xpc_max_depth")]) := rfl
  unfold Elixir.Cordial.HTTP2XPCLawsTest.«xpc_max_depth_rejected:ensures/2»
  rw [henc, herr_def]
  simp only [bind, Except.bind, Lynx.Except.andAlso, Erlang.erlang.«=:=/2_self», Lynx.Term.true]
  rw [hdec]
  exact Erlang.erlang.«=:=/2_self» _

end XPCProofs
