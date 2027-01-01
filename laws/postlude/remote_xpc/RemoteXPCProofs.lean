module

public import Lynx
public import Erlang.lists
public import Elixir.Cordial.Error
public import Elixir.Cordial.Wire.HTTP2
public import Elixir.Cordial.Wire.XPC
public import Elixir.Cordial.Machine.RemoteXPC
public import Elixir.Cordial.RemoteXPCLawsTest

@[expose] public section

namespace RemoteXPCProofs

set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192

open Lynx.Term.Bitstring

/-! ### Common bitstring & bitwise helpers -/

private def bin (bs : List UInt8) : Lynx.Term :=
  .bitstring ⟨bs.toArray⟩ 0 (valid_aligned _)

@[simp] private theorem raw_emptyBa_size : (⟨#[]⟩ : ByteArray).size = 0 := rfl

@[simp] private theorem is_binary_ba (b : ByteArray) (v : Valid b 0) :
    Erlang.erlang.«is_binary/1» (.bitstring b 0 v) = .ok Lynx.Term.true := rfl

@[simp] private theorem byte_size_ba (b : ByteArray) (v : Valid b 0) :
    Erlang.erlang.«byte_size/1» (.bitstring b 0 v) = .ok (.integer b.size) := rfl

@[simp] private theorem is_binary_bin (bs : List UInt8) :
    Erlang.erlang.«is_binary/1» (bin bs) = .ok Lynx.Term.true := rfl

@[simp] private theorem byte_size_bin (bs : List UInt8) :
    Erlang.erlang.«byte_size/1» (bin bs) = .ok (.integer bs.length) := by
  simp [bin, ByteArray.size]

private theorem ba_size_pos_of_ne_empty {b : ByteArray} (h : b ≠ ByteArray.empty) : 0 < b.size := by
  rcases b with ⟨⟨l⟩⟩
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => simp [ByteArray.size]

@[simp] private theorem int_cast_0 : ((0 : Nat) : Int) = 0 := rfl
@[simp] private theorem int_cast_1 : ((1 : Nat) : Int) = 1 := rfl
@[simp] private theorem int_cast_3 : ((3 : Nat) : Int) = 3 := rfl
@[simp] private theorem int_cast_4 : ((4 : Nat) : Int) = 4 := rfl
@[simp] private theorem int_cast_5 : ((5 : Nat) : Int) = 5 := rfl
@[simp] private theorem int_cast_6 : ((6 : Nat) : Int) = 6 := rfl
@[simp] private theorem int_cast_7 : ((7 : Nat) : Int) = 7 := rfl
@[simp] private theorem int_cast_8 : ((8 : Nat) : Int) = 8 := rfl
@[simp] private theorem int_cast_12 : ((12 : Nat) : Int) = 12 := rfl

private theorem band_0_1 : Erlang.erlang.«band/2» (.integer 0) (.integer 1) = .ok (.integer 0) := rfl
private theorem band_1_1 : Erlang.erlang.«band/2» (.integer 1) (.integer 1) = .ok (.integer 1) := rfl
private theorem band_0_8 : Erlang.erlang.«band/2» (.integer 0) (.integer 8) = .ok (.integer 0) := rfl
private theorem band_4_8 : Erlang.erlang.«band/2» (.integer 4) (.integer 8) = .ok (.integer 0) := rfl
private theorem band_4_32 : Erlang.erlang.«band/2» (.integer 4) (.integer 32) = .ok (.integer 0) := rfl
private theorem bor_1_0 : Erlang.erlang.«bor/2» (.integer 1) (.integer 0) = .ok (.integer 1) := rfl
private theorem rem_6_6 : Erlang.erlang.«rem/2» (.integer 6) (.integer 6) = .ok (.integer 0) := rfl
private theorem map_size_empty : Erlang.erlang.«map_size/1» (.map []) = .ok (.integer 0) := rfl
private theorem is_map_key_empty (k : Lynx.Term) :
    Erlang.erlang.«is_map_key/2» k (.map []) = .ok (.atom "false") := rfl
private theorem list_pp_nil_0 :
    Erlang.erlang.«++/2» .nil .nil = .ok .nil := rfl
private theorem list_pp_nil_1 (a : Lynx.Term) :
    Erlang.erlang.«++/2» (.cons a .nil) .nil = .ok (.cons a .nil) := rfl
private theorem list_pp_nil_2 (a b : Lynx.Term) :
    Erlang.erlang.«++/2» (.cons a (.cons b .nil)) .nil = .ok (.cons a (.cons b .nil)) := rfl

private theorem binarySegment_bin (bs : List UInt8) :
    binarySegment (bin bs) (.atom "all") 8 = .ok (bin bs) :=
  binarySegment_aligned ⟨bs.toArray⟩

private theorem append_ba (a b : ByteArray) :
    append (.bitstring a 0 (valid_aligned _)) (.bitstring b 0 (valid_aligned _)) =
      .ok (.bitstring ⟨a.data ++ b.data⟩ 0 (valid_aligned _)) := by
  rcases a with ⟨⟨la⟩⟩
  rcases b with ⟨⟨lb⟩⟩
  simp [append_bytes]

private theorem append_bin (a b : List UInt8) :
    append (bin a) (bin b) = .ok (bin (a ++ b)) := by
  simp [bin, append_bytes]

private theorem append_bin_empty (a : List UInt8) :
    append (bin a) (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) = .ok (bin a) := by
  simpa [bin] using append_bin a []

private theorem ofBitsAligned (bits : List Bool) (hmod : bits.length % 8 = 0) :
    ofBits bits = .bitstring (pack bits) 0 (valid_aligned _) := by
  unfold ofBits
  have hfin : (⟨bits.length % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = 0 := Fin.ext hmod
  congr 1

private theorem matchTail_aligned_ba (bytes : ByteArray) :
    matchTail (.bitstring bytes 0 (valid_aligned _)) (.atom "all") 8 = Bool.true := by
  simp only [matchTail, bitSize]
  by_cases h : bytes.size = 0 <;> simp [h]

private theorem matchBinary_all_ba (bytes : ByteArray) :
    matchBinary (.bitstring bytes 0 (valid_aligned _)) (.integer bytes.size) 8 =
      some (.bitstring bytes 0 (valid_aligned _), .bitstring ⟨#[]⟩ 0 (valid_aligned _)) := by
  rcases bytes with ⟨⟨bs⟩⟩
  have hsz : bs.length * 8 ≤ bitSize ⟨bs.toArray⟩ 0 := by
    simp only [bitSize, ByteArray.size, List.size_toArray]
    by_cases h : bs.length = 0 <;> simp [h]
  simp [matchBinary, ByteArray.size, hsz, show bs.length * 8 / 8 = bs.length by omega]

private theorem append_empty_left_ba (bytes : ByteArray) :
    append (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.bitstring bytes 0 (valid_aligned _)) =
      .ok (.bitstring bytes 0 (valid_aligned _)) := by
  rcases bytes with ⟨⟨bs⟩⟩
  simp [append_bytes]

private theorem matchEnd_empty_ba :
    matchEnd (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) = Bool.true := by decide

private theorem matchEnd_nonempty_ba (bs : ByteArray) (hpos : 0 < bs.size) :
    matchEnd (.bitstring bs 0 (valid_aligned _)) = Bool.false := by
  have hne : bs ≠ ByteArray.empty := by
    intro h; subst h; simp at hpos
  simp [matchEnd, bitSize, hne, show bs.size * 8 ≠ 0 by omega]

private theorem matchInteger_be_const (v w : Nat) (hv : v < 2 ^ w) (tail : List Bool) :
    matchInteger (ofBits (integerBits (v : Int) w Bool.false ++ tail))
      (.integer w) 1 Bool.false Bool.false = some (.integer v, ofBits tail) := by
  have h := matchInteger_prefix (integerBits (v : Int) w Bool.false) tail
  simp only [integerBits_length, decodeInteger_integerBits, Nat.mod_eq_of_lt hv] at h
  exact h

private def hdrBits (len tc fl sid : Int) : List Bool :=
  integerBits len 24 Bool.false ++
    (integerBits tc 8 Bool.false ++
      (integerBits fl 8 Bool.false ++
        (integerBits 0 1 Bool.false ++ integerBits sid 31 Bool.false)))

private theorem hdrBits_length (len tc fl sid : Int) :
    (hdrBits len tc fl sid).length = 72 := by
  simp [hdrBits]

private theorem wire_mod8 (len tc fl sid : Int) (payload : ByteArray) :
    (hdrBits len tc fl sid ++ toBits payload 0).length % 8 = 0 := by
  rw [List.length_append, hdrBits_length, toBits_length_aligned]
  omega

private theorem wire_pack_size (len tc fl sid : Int) (payload : ByteArray) :
    (pack (hdrBits len tc fl sid ++ toBits payload 0)).size = 9 + payload.size := by
  rw [pack_size, List.length_append, hdrBits_length, toBits_length_aligned]
  omega

private def frameWire (len tc fl sid : Int) (payload : ByteArray) : ByteArray :=
  pack (hdrBits len tc fl sid ++ toBits payload 0)

private theorem frameWire_size (len tc fl sid : Int) (payload : ByteArray) :
    (frameWire len tc fl sid payload).size = 9 + payload.size :=
  wire_pack_size len tc fl sid payload

private theorem build_frame_bits (len tc fl sid : Int) (payload : ByteArray) :
    Except.bind (integerSegment (.integer len) (.integer 24) 1 Bool.false) (fun s0 =>
      Except.bind (Except.bind (integerSegment (.integer tc) (.integer 8) 1 Bool.false) (fun s1 =>
        Except.bind (Except.bind (integerSegment (.integer fl) (.integer 8) 1 Bool.false) (fun s2 =>
          Except.bind (Except.bind (integerSegment (.integer 0) (.integer 1) 1 Bool.false) (fun s3 =>
            Except.bind (Except.bind (integerSegment (.integer sid) (.integer 31) 1 Bool.false) (fun s4 =>
              Except.bind (binarySegment (.bitstring payload 0 (valid_aligned _)) (.atom "all") 8) (fun t =>
                append s4 t)))
              (fun t => append s3 t)))
            (fun t => append s2 t)))
          (fun t => append s1 t)))
        (fun t => append s0 t)) =
      .ok (.bitstring (frameWire len tc fl sid payload) 0 (valid_aligned _)) := by
  have hof : ofBits (toBits payload 0) = .bitstring payload 0 (valid_aligned _) :=
    ofBits_toBits_aligned payload
  have hmod := wire_mod8 len tc fl sid payload
  simp only [binarySegment_aligned]
  rw [← hof]
  simp [integerSegment, Except.bind, hdrBits, frameWire, append_bits, List.append_assoc]
  exact ofBitsAligned _ (by simpa [hdrBits, List.append_assoc] using hmod)

private theorem match_frame_header (len tc fl sid : Int) (payload : ByteArray)
    (hlen0 : 0 ≤ len) (hlen : len < 2 ^ 24)
    (htc0 : 0 ≤ tc) (htc : tc < 256)
    (hfl0 : 0 ≤ fl) (hfl : fl < 256)
    (hsid0 : 0 ≤ sid) (hsid : sid < 2 ^ 31) :
    let wire := Lynx.Term.bitstring (frameWire len tc fl sid payload) 0 (valid_aligned _)
    let r1 := ofBits (integerBits tc 8 Bool.false ++
        (integerBits fl 8 Bool.false ++
          (integerBits 0 1 Bool.false ++ (integerBits sid 31 Bool.false ++ toBits payload 0))))
    let r2 := ofBits (integerBits fl 8 Bool.false ++
        (integerBits 0 1 Bool.false ++ (integerBits sid 31 Bool.false ++ toBits payload 0)))
    let r3 := ofBits (integerBits 0 1 Bool.false ++
        (integerBits sid 31 Bool.false ++ toBits payload 0))
    let r4 := ofBits (integerBits sid 31 Bool.false ++ toBits payload 0)
    matchInteger wire (.integer 24) 1 Bool.false Bool.false = some (.integer len, r1) ∧
    matchInteger r1 (.integer 8) 1 Bool.false Bool.false = some (.integer tc, r2) ∧
    matchInteger r2 (.integer 8) 1 Bool.false Bool.false = some (.integer fl, r3) ∧
    matchInteger r3 (.integer 1) 1 Bool.false Bool.false = some (.integer 0, r4) ∧
    matchInteger r4 (.integer 31) 1 Bool.false Bool.false =
      some (.integer sid, .bitstring payload 0 (valid_aligned _)) := by
  obtain ⟨lenN, rfl⟩ := Int.eq_ofNat_of_zero_le hlen0
  obtain ⟨tcN, rfl⟩ := Int.eq_ofNat_of_zero_le htc0
  obtain ⟨flN, rfl⟩ := Int.eq_ofNat_of_zero_le hfl0
  obtain ⟨sidN, rfl⟩ := Int.eq_ofNat_of_zero_le hsid0
  have hmod := wire_mod8 (lenN : Int) (tcN : Int) (flN : Int) (sidN : Int) payload
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change matchInteger (.bitstring (pack (hdrBits lenN tcN flN sidN ++ toBits payload 0)) 0 (valid_aligned _))
      (.integer 24) 1 Bool.false Bool.false = _
    rw [← ofBitsAligned _ hmod]
    simpa [hdrBits, List.append_assoc] using matchInteger_be_const lenN 24 (by omega)
      (integerBits (tcN : Int) 8 Bool.false ++
        (integerBits (flN : Int) 8 Bool.false ++
          (integerBits 0 1 Bool.false ++ (integerBits (sidN : Int) 31 Bool.false ++ toBits payload 0))))
  · exact matchInteger_be_const tcN 8 (by omega)
      (integerBits (flN : Int) 8 Bool.false ++
        (integerBits 0 1 Bool.false ++ (integerBits (sidN : Int) 31 Bool.false ++ toBits payload 0)))
  · exact matchInteger_be_const flN 8 (by omega)
      (integerBits 0 1 Bool.false ++ (integerBits (sidN : Int) 31 Bool.false ++ toBits payload 0))
  · exact matchInteger_be_const 0 1 (by decide)
      (integerBits (sidN : Int) 31 Bool.false ++ toBits payload 0)
  · simpa [ofBits_toBits_aligned] using matchInteger_be_const sidN 31 (by omega) (toBits payload 0)

/-! ### Little-endian u32/u64 helpers for XPC headers -/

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

private theorem integerSegment_u32_int (n : Int) (hn : 0 ≤ n) :
    integerSegment (.integer n) (.integer 32) 1 Bool.true = .ok (bin (u32Bytes n.toNat)) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  exact integerSegment_u32_little k

private theorem integerSegment_u64_int (n : Int) (hn : 0 ≤ n) :
    integerSegment (.integer n) (.integer 64) 1 Bool.true = .ok (bin (u64Bytes n.toNat)) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  exact integerSegment_u64_little k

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

/-! ### Generic HTTP/2 encode_frame & feed_single lemmas -/

private def frameTerm (ty : String) (fl sid : Int) (payload : Lynx.Term) : Lynx.Term :=
  .map [(.atom "type", .atom ty), (.atom "flags", .integer fl),
    (.atom "stream_id", .integer sid), (.atom "payload", payload)]

private theorem validate_header_length_data0 (len : Int) :
    Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom "data") (.integer 0) (.integer len) =
      .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_header_length/3»; rfl

private theorem validate_header_length_settings6 :
    Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom "settings") (.integer 0) (.integer 6) =
      .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_header_length/3»; rfl

private theorem validate_header_length_settings12 :
    Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom "settings") (.integer 0) (.integer 12) =
      .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_header_length/3»; rfl

private theorem validate_header_length_settings_ack0 :
    Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom "settings") (.integer 1) (.integer 0) =
      .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_header_length/3»; rfl

private theorem validate_header_length_wu4 :
    Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom "window_update") (.integer 0) (.integer 4) =
      .ok (.atom "ok") := rfl

private theorem validate_header_length_headers4 :
    Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom "headers") (.integer 4) (.integer 0) =
      .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_header_length/3»; rfl

private theorem validate_header_length_goaway8 :
    Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom "goaway") (.integer 0) (.integer 8) =
      .ok (.atom "ok") := rfl

private theorem validate_header_length_rst4 :
    Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom "rst_stream") (.integer 0) (.integer 4) =
      .ok (.atom "ok") := rfl

private theorem validate_header_length_ping0 :
    Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom "ping") (.integer 0) (.integer 8) =
      .ok (.atom "ok") := rfl

private theorem validate_header_length_ping1 :
    Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom "ping") (.integer 1) (.integer 8) =
      .ok (.atom "ok") := rfl

private theorem validate_payload_data0 (p : Lynx.Term) :
    Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom "data") (.integer 0) p = .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»; rfl

private theorem validate_payload_settings_ack (p : Lynx.Term) :
    Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom "settings") (.integer 1) p = .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»; rfl

private theorem validate_payload_headers4 (p : Lynx.Term) :
    Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom "headers") (.integer 4) p = .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»
  simp [Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_4_8, band_4_32,
    Elixir.Cordial.Wire.HTTP2.«strip_priority/2»]

private theorem validate_payload_goaway (p : Lynx.Term) :
    Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom "goaway") (.integer 0) p = .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»; rfl

private theorem validate_payload_rst (p : Lynx.Term) :
    Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom "rst_stream") (.integer 0) p = .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»; rfl

private theorem validate_payload_ping0 (p : Lynx.Term) :
    Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom "ping") (.integer 0) p = .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»; rfl

private theorem validate_payload_ping1 (p : Lynx.Term) :
    Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom "ping") (.integer 1) p = .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»; rfl

private theorem encode_frame_ok
    (ty : String) (tc fl sid : Nat) (payload : ByteArray)
    (hfl : fl ≤ 255) (hsid : sid ≤ 2147483647) (hsz : payload.size ≤ 16777215)
    (henc_ty : Elixir.Cordial.Wire.HTTP2.«encode_type/1» (.atom ty) = .ok (.tuple #[.atom "ok", .integer tc]))
    (hvsid : Elixir.Cordial.Wire.HTTP2.«validate_stream_id/2» (.atom ty) (.integer sid) = .ok (.atom "ok"))
    (hvlen : Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom ty) (.integer fl) (.integer payload.size) = .ok (.atom "ok"))
    (hvpay : Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom ty) (.integer fl) (.bitstring payload 0 (valid_aligned _)) = .ok (.atom "ok")) :
    Elixir.Cordial.Wire.HTTP2.«encode_frame/1»
      (frameTerm ty fl sid (.bitstring payload 0 (valid_aligned _))) =
      .ok (.tuple #[.atom "ok", .bitstring (frameWire payload.size tc fl sid payload) 0 (valid_aligned _)]) := by
  have hnot_big : ¬ (16777215 : Int) < (payload.size : Int) := by omega
  have hfl' : (fl : Int) ≤ 255 := by omega
  have hsid' : (sid : Int) ≤ 2147483647 := by omega
  simp [Elixir.Cordial.Wire.HTTP2.«encode_frame/1»,
    Elixir.Cordial.Wire.HTTP2.«encode_frame/2»,
    frameTerm, Lynx.Term.getMapKeys,
    Elixir.Cordial.Wire.HTTP2.«check_encode_size/2»,
    Elixir.Cordial.Wire.HTTP2.«validate_header/5»,
    henc_ty, hvsid, hvlen, hvpay, hfl', hsid', hnot_big, build_frame_bits]

private theorem take_raw_empty_16m :
    Elixir.Cordial.Wire.HTTP2.«take_raw/2» (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.integer 16777216) =
      .ok (.tuple #[.atom "more", .bitstring ⟨#[]⟩ 0 (valid_aligned _)]) := by
  unfold Elixir.Cordial.Wire.HTTP2.«take_raw/2»
  simp

private theorem feed_single_frame_ok
    (ty : String) (tc fl sid : Nat) (payload : ByteArray)
    (htc : tc < 256) (hfl : fl < 256) (hsid : sid < 2 ^ 31) (hsz : payload.size < 2 ^ 24)
    (hdec_ty : Elixir.Cordial.Wire.HTTP2.«decode_type/1» (.integer tc) = .ok (.atom ty))
    (hvsid : Elixir.Cordial.Wire.HTTP2.«validate_stream_id/2» (.atom ty) (.integer sid) = .ok (.atom "ok"))
    (hvlen : Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom ty) (.integer fl) (.integer payload.size) = .ok (.atom "ok"))
    (hvpay : Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom ty) (.integer fl) (.bitstring payload 0 (valid_aligned _)) = .ok (.atom "ok")) :
    Elixir.Cordial.Wire.HTTP2.«feed/3» (.bitstring ⟨#[]⟩ 0 (valid_aligned _))
      (.bitstring (frameWire payload.size tc fl sid payload) 0 (valid_aligned _)) (.integer 16777216) =
      .ok (.tuple #[.atom "ok",
        .cons (frameTerm ty fl sid (.bitstring payload 0 (valid_aligned _))) .nil,
        .bitstring ⟨#[]⟩ 0 (valid_aligned _)]) := by
  have ⟨hm0, hm1, hm2, hm3, hm4⟩ := match_frame_header payload.size tc fl sid payload
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmt := matchTail_aligned_ba payload
  have hmb := matchBinary_all_ba payload
  have hmt_nil := matchTail_aligned_ba ⟨#[]⟩
  have hwsz := frameWire_size payload.size tc fl sid payload
  have hnot_lt9 : ¬ (9 + (payload.size : Int)) < 9 := by omega
  have hnot_big : ¬ (16777216 : Int) < (payload.size : Int) := by omega
  have hnot_lt_sz : ¬ (payload.size : Int) < (payload.size : Int) := by omega
  have htake :
      Elixir.Cordial.Wire.HTTP2.«take_raw/2»
        (.bitstring (frameWire payload.size tc fl sid payload) 0 (valid_aligned _)) (.integer 16777216) =
        .ok (.tuple #[.atom "ok",
          frameTerm ty fl sid (.bitstring payload 0 (valid_aligned _)),
          .bitstring ⟨#[]⟩ 0 (valid_aligned _)]) := by
    simp only [Elixir.Cordial.Wire.HTTP2.«take_raw/2»,
      is_binary_ba, byte_size_ba, hwsz,
      hm0, hm1, hm2, hm3, hm4, hmt, Lynx.Term.Bitstring.extract,
      hdec_ty, Elixir.Cordial.Wire.HTTP2.«validate_header/5»,
      Elixir.Cordial.Wire.HTTP2.«take_payload/6», hmb, hmt_nil]
    simp [hnot_lt9, hnot_big, hvsid, hvlen, hvpay, hnot_lt_sz, frameTerm]
  have hdrain :
      Elixir.Cordial.Wire.HTTP2.«drain/3»
        (.bitstring (frameWire payload.size tc fl sid payload) 0 (valid_aligned _)) (.integer 16777216) .nil =
        .ok (.tuple #[.atom "ok",
          .cons (frameTerm ty fl sid (.bitstring payload 0 (valid_aligned _))) .nil,
          .bitstring ⟨#[]⟩ 0 (valid_aligned _)]) := by
    rw [Elixir.Cordial.Wire.HTTP2.«drain/3».eq_def, htake]
    simp only [bind, Except.bind]
    rw [Elixir.Cordial.Wire.HTTP2.«drain/3».eq_def, take_raw_empty_16m]
    rfl
  unfold Elixir.Cordial.Wire.HTTP2.«feed/3»
  simp [binarySegment_aligned, append_empty_left_ba, Except.bind, hdrain, Erlang.lists.«reverse/1»]

private def newState (phase : String) (pmf : Int) (pre b1 b3 : Lynx.Term) : Lynx.Term :=
  .map [
    (.atom "__struct__", .atom "Elixir.Cordial.Machine.RemoteXPC"),
    (.atom "client_dict", .atom "nil"),
    (.atom "h2_buffer", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
    (.atom "owed_connection", .integer 0),
    (.atom "owed_stream_1", .integer 0),
    (.atom "owed_stream_3", .integer 0),
    (.atom "peer_max_frame", .integer pmf),
    (.atom "phase", .atom phase),
    (.atom "pre_handshake_data", pre),
    (.atom "xpc_buffer_1", b1),
    (.atom "xpc_buffer_3", b3),
    (.atom "max_frame_size", .integer 16777216)
  ]

private def litState (phase : String) : Lynx.Term :=
  .map [
    (.atom "__struct__", .atom "Elixir.Cordial.Machine.RemoteXPC"),
    (.atom "client_dict", .atom "nil"),
    (.atom "h2_buffer", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
    (.atom "max_frame_size", .integer 16777216),
    (.atom "owed_connection", .integer 0),
    (.atom "owed_stream_1", .integer 0),
    (.atom "owed_stream_3", .integer 0),
    (.atom "peer_max_frame", .integer 16384),
    (.atom "pre_handshake_data", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
    (.atom "xpc_buffer_1", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
    (.atom "xpc_buffer_3", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
    (.atom "phase", .atom phase)
  ]

private def sortedState (phase : String) : Lynx.Term :=
  .map [
    (.atom "__struct__", .atom "Elixir.Cordial.Machine.RemoteXPC"),
    (.atom "client_dict", .atom "nil"),
    (.atom "h2_buffer", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
    (.atom "max_frame_size", .integer 16777216),
    (.atom "owed_connection", .integer 0),
    (.atom "owed_stream_1", .integer 0),
    (.atom "owed_stream_3", .integer 0),
    (.atom "peer_max_frame", .integer 16384),
    (.atom "phase", .atom phase),
    (.atom "pre_handshake_data", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
    (.atom "xpc_buffer_1", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
    (.atom "xpc_buffer_3", .bitstring ⟨#[]⟩ 0 (valid_aligned _))
  ]

private def sortedClosedState : Lynx.Term := sortedState "closed"

private theorem exact_eq_closed_tuple (actions : Lynx.Term) :
    Erlang.erlang.«=:=/2» (.tuple #[litState "closed", actions])
      (.tuple #[sortedClosedState, actions]) = .ok Lynx.Term.true := by
  have hmap : Lynx.Term.compareExact (Lynx.Term.fuel (litState "closed") sortedClosedState)
      (litState "closed") sortedClosedState = Ordering.eq := by decide
  simp [Erlang.erlang.«=:=/2», Lynx.Term.equalExact_eq_decide, Lynx.Term.compareExact_tuple,
    List.compareLex, hmap, Lynx.Term.compareExact_self]

/-! ### Settings frame (max_frame_size) helpers -/

private def settingsPayloadBits (mf : Nat) : List Bool :=
  integerBits 5 16 Bool.false ++ integerBits (mf : Int) 32 Bool.false

private theorem settingsPayloadBits_len (mf : Nat) : (settingsPayloadBits mf).length = 48 := by
  simp [settingsPayloadBits]

private theorem settingsPayload_size (mf : Nat) :
    (pack (settingsPayloadBits mf)).size = 6 := by
  rw [pack_size, settingsPayloadBits_len]

private theorem settings_payload_match (mf : Nat) (hhi : mf < 2 ^ 32) :
    matchInteger (.bitstring (pack (settingsPayloadBits mf)) 0 (valid_aligned _))
      (.integer 16) 1 Bool.false Bool.false =
      some (.integer 5, ofBits (integerBits (mf : Int) 32 Bool.false)) ∧
    matchInteger (ofBits (integerBits (mf : Int) 32 Bool.false))
      (.integer 32) 1 Bool.false Bool.false =
      some (.integer mf, .bitstring ⟨#[]⟩ 0 (valid_aligned _)) := by
  constructor
  · rw [← ofBitsAligned (settingsPayloadBits mf) (by rw [settingsPayloadBits_len])]
    exact matchInteger_be_const 5 16 (by decide) (integerBits (mf : Int) 32 Bool.false)
  · exact matchInteger_be_const mf 32 hhi []

private theorem validate_settings_empty :
    Elixir.Cordial.Wire.HTTP2.«validate_settings_payload/1»
      (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) = .ok (.atom "ok") := by
  unfold Elixir.Cordial.Wire.HTTP2.«validate_settings_payload/1»
  simp [matchEnd_empty_ba]

private theorem validate_settings_max_frame (mf : Nat) (hlo : 16384 ≤ mf) (hhi : mf ≤ 16777215) :
    Elixir.Cordial.Wire.HTTP2.«validate_settings_payload/1»
      (.bitstring (pack (settingsPayloadBits mf)) 0 (valid_aligned _)) = .ok (.atom "ok") := by
  have ⟨hm1, hm2⟩ := settings_payload_match mf (by omega)
  have hval :
      Elixir.Cordial.Wire.HTTP2.«validate_setting_value/2» (.atom "max_frame_size") (.integer mf) =
        .ok (.atom "ok") := by
    unfold Elixir.Cordial.Wire.HTTP2.«validate_setting_value/2»
    simp [show (16384 : Int) ≤ mf by omega, show (mf : Int) ≤ 16777215 by omega]
  have hne_end := matchEnd_nonempty_ba (pack (settingsPayloadBits mf)) (by rw [settingsPayload_size]; omega)
  unfold Elixir.Cordial.Wire.HTTP2.«validate_settings_payload/1»
  simp [hne_end, hm1, hm2, matchTail_aligned_ba, Lynx.Term.Bitstring.extract,
    Elixir.Cordial.Wire.HTTP2.«setting_name/1», hval, validate_settings_empty]

private theorem decode_settings_max_frame (mf : Nat) (hlo : 16384 ≤ mf) (hhi : mf ≤ 16777215) :
    Elixir.Cordial.Wire.HTTP2.«decode_settings/1»
      (frameTerm "settings" 0 0 (.bitstring (pack (settingsPayloadBits mf)) 0 (valid_aligned _))) =
      .ok (.tuple #[.atom "ok", .cons (.tuple #[.atom "max_frame_size", .integer mf]) .nil]) := by
  have ⟨hm1, hm2⟩ := settings_payload_match mf (by omega)
  have hval :
      Elixir.Cordial.Wire.HTTP2.«validate_setting_value/2» (.atom "max_frame_size") (.integer mf) =
        .ok (.atom "ok") := by
    unfold Elixir.Cordial.Wire.HTTP2.«validate_setting_value/2»
    simp [show (16384 : Int) ≤ mf by omega, show (mf : Int) ≤ 16777215 by omega]
  have hne_end := matchEnd_nonempty_ba (pack (settingsPayloadBits mf)) (by rw [settingsPayload_size]; omega)
  have hbase :
      Elixir.Cordial.Wire.HTTP2.«decode_settings_entries/2»
        (.bitstring ⟨#[]⟩ 0 (valid_aligned _))
        (.cons (.tuple #[.atom "max_frame_size", .integer mf]) .nil) =
        .ok (.tuple #[.atom "ok", .cons (.tuple #[.atom "max_frame_size", .integer mf]) .nil]) := by
    unfold Elixir.Cordial.Wire.HTTP2.«decode_settings_entries/2»
    simp [matchEnd_empty_ba, Erlang.lists.«reverse/1»]
  have hentries :
      Elixir.Cordial.Wire.HTTP2.«decode_settings_entries/2»
        (.bitstring (pack (settingsPayloadBits mf)) 0 (valid_aligned _)) .nil =
        .ok (.tuple #[.atom "ok", .cons (.tuple #[.atom "max_frame_size", .integer mf]) .nil]) := by
    unfold Elixir.Cordial.Wire.HTTP2.«decode_settings_entries/2»
    simp [hne_end, hm1, hm2, matchTail_aligned_ba, Lynx.Term.Bitstring.extract,
      Elixir.Cordial.Wire.HTTP2.«setting_name/1», hval, hbase]
  unfold Elixir.Cordial.Wire.HTTP2.«decode_settings/1»
  simp [frameTerm, Lynx.Term.getMapKeys, settingsPayload_size, settingsPayloadBits_len,
    rem_6_6, Lynx.Except.tryWith, Erlang.erlang.«/=/2»,
    Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_0_1, hentries]

private theorem encode_and_feed_settings_max_frame (mf : Nat) (hlo : 16384 ≤ mf) (hhi : mf ≤ 16777215) :
    let payload := pack (settingsPayloadBits mf)
    let frame := frameTerm "settings" 0 0 (.bitstring payload 0 (valid_aligned _))
    let wire := Lynx.Term.bitstring (frameWire 6 4 0 0 payload) 0 (valid_aligned _)
    Elixir.Cordial.Wire.HTTP2.«settings_frame/1»
        (.cons (.tuple #[.atom "max_frame_size", .integer mf]) .nil) = .ok frame ∧
    Elixir.Cordial.Wire.HTTP2.«encode_frame/1» frame = .ok (.tuple #[.atom "ok", wire]) ∧
    Elixir.Cordial.Wire.HTTP2.«feed/3» (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) wire (.integer 16777216) =
      .ok (.tuple #[.atom "ok", .cons frame .nil, .bitstring ⟨#[]⟩ 0 (valid_aligned _)]) := by
  have hbits :
      append (.bitstring ⟨#[]⟩ 0 (valid_aligned _))
        (ofBits (integerBits 5 16 Bool.false ++ integerBits (mf : Int) 32 Bool.false)) =
        .ok (.bitstring (pack (settingsPayloadBits mf)) 0 (valid_aligned _)) := by
    change append (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (ofBits (settingsPayloadBits mf)) = _
    rw [ofBitsAligned _ (by rw [settingsPayloadBits_len]), append_empty_left_ba]
  have henc_s_base :
      Elixir.Cordial.Wire.HTTP2.«encode_settings/2» .nil
        (.bitstring (pack (settingsPayloadBits mf)) 0 (valid_aligned _)) =
        .ok (.bitstring (pack (settingsPayloadBits mf)) 0 (valid_aligned _)) := rfl
  have hsf :
      Elixir.Cordial.Wire.HTTP2.«settings_frame/1»
          (.cons (.tuple #[.atom "max_frame_size", .integer mf]) .nil) =
        .ok (frameTerm "settings" 0 0 (.bitstring (pack (settingsPayloadBits mf)) 0 (valid_aligned _))) := by
    unfold Elixir.Cordial.Wire.HTTP2.«settings_frame/1»
    unfold Elixir.Cordial.Wire.HTTP2.«encode_settings/2»
    simp [Elixir.Cordial.Wire.HTTP2.«setting_id/1»,
      show (mf : Int) ≤ 4294967295 by omega,
      integerSegment, binarySegment_aligned, Except.bind, append_bits, hbits, henc_s_base, frameTerm]
  have hvsp := validate_settings_max_frame mf hlo hhi
  have hvp :
      Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom "settings") (.integer 0)
        (.bitstring (pack (settingsPayloadBits mf)) 0 (valid_aligned _)) = .ok (.atom "ok") := by
    unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»
    simp [Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_0_1, hvsp]
  have hps := settingsPayload_size mf
  have henc := encode_frame_ok "settings" 4 0 0 (pack (settingsPayloadBits mf))
    (by decide) (by decide) (by omega) rfl rfl (by rw [hps]; exact validate_header_length_settings6) hvp
  have hfeed := feed_single_frame_ok "settings" 4 0 0 (pack (settingsPayloadBits mf))
    (by decide) (by decide) (by decide) (by omega) rfl rfl (by rw [hps]; exact validate_header_length_settings6) hvp
  simp only [hps, int_cast_6, int_cast_4, int_cast_0] at henc hfeed
  exact ⟨hsf, henc, hfeed⟩

/-! ### Fast symbolic preface, settings ACK, headers, & XPC init wire helpers -/

private theorem settings_ack_wire_is_binary :
    ∃ b : ByteArray,
      Elixir.Cordial.Wire.HTTP2.«encode_frame/1»
        (.map [(.atom "flags", .integer 1),
          (.atom "payload", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
          (.atom "stream_id", .integer 0),
          (.atom "type", .atom "settings")]) =
        .ok (.tuple #[.atom "ok", .bitstring b 0 (valid_aligned _)]) := by
  refine ⟨frameWire 0 4 1 0 ⟨#[]⟩, ?_⟩
  unfold Elixir.Cordial.Wire.HTTP2.«encode_frame/1» Elixir.Cordial.Wire.HTTP2.«encode_frame/2»
  simp [Lynx.Term.getMapKeys,
    Elixir.Cordial.Wire.HTTP2.«encode_type/1»,
    Elixir.Cordial.Wire.HTTP2.«check_encode_size/2»,
    Elixir.Cordial.Wire.HTTP2.«validate_header/5»,
    Elixir.Cordial.Wire.HTTP2.«validate_stream_id/2»,
    validate_header_length_settings_ack0, validate_payload_settings_ack,
    build_frame_bits]

private theorem headers_frame_wire_is_binary (sid : Nat) (hsid : sid = 1 ∨ sid = 3) :
    ∃ b : ByteArray,
      Elixir.Cordial.Wire.HTTP2.«encode_frame/1»
        (frameTerm "headers" 4 sid (.bitstring ⟨#[]⟩ 0 (valid_aligned _))) =
        .ok (.tuple #[.atom "ok", .bitstring b 0 (valid_aligned _)]) := by
  refine ⟨frameWire 0 1 4 sid ⟨#[]⟩, ?_⟩
  have henc := encode_frame_ok "headers" 1 4 sid ⟨#[]⟩
    (by decide) (by rcases hsid with rfl | rfl <;> decide) (by decide)
    rfl (by rcases hsid with rfl | rfl <;> rfl)
    validate_header_length_headers4 (validate_payload_headers4 _)
  simpa using henc

private theorem build_client_preface_is_binary :
    ∃ b : ByteArray,
      Elixir.Cordial.Machine.RemoteXPC.«build_client_preface/0» =
        .ok (.bitstring b 0 (valid_aligned _)) := by
  let sBits1 := integerBits 4 16 Bool.false ++ integerBits 1048576 32 Bool.false
  let sBits2 := integerBits 3 16 Bool.false ++ integerBits 100 32 Bool.false
  let sBits := sBits1 ++ sBits2
  have hsLen1 : sBits1.length = 48 := by simp [sBits1]
  have hsLen2 : sBits2.length = 48 := by simp [sBits2]
  have hsLen : sBits.length = 96 := by simp [sBits, sBits1, sBits2]
  have hsSize : (pack sBits).size = 12 := by rw [pack_size, hsLen]
  have hsSize2 : (pack sBits2).size = 6 := by rw [pack_size, hsLen2]
  have hjoin1 :
      append (.bitstring ⟨#[]⟩ 0 (valid_aligned _))
        (ofBits (integerBits 4 16 Bool.false ++ integerBits 1048576 32 Bool.false)) =
        .ok (.bitstring (pack sBits1) 0 (valid_aligned _)) := by
    change append (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (ofBits sBits1) = _
    rw [ofBitsAligned _ (by rw [hsLen1]), append_empty_left_ba]
  have hjoin2 :
      append (.bitstring (pack sBits1) 0 (valid_aligned _))
        (ofBits (integerBits 3 16 Bool.false ++ integerBits 100 32 Bool.false)) =
        .ok (.bitstring (pack sBits) 0 (valid_aligned _)) := by
    change append (.bitstring (pack sBits1) 0 (valid_aligned _)) (ofBits sBits2) = _
    rw [← ofBitsAligned sBits1 (by rw [hsLen1]), append_bits]
    exact congrArg Except.ok (ofBitsAligned sBits (by rw [hsLen]))
  have henc_s :
      Elixir.Cordial.Wire.HTTP2.«settings_frame/1»
        (.cons (.tuple #[.atom "initial_window_size", .integer 1048576])
          (.cons (.tuple #[.atom "max_concurrent_streams", .integer 100]) .nil)) =
        .ok (frameTerm "settings" 0 0 (.bitstring (pack sBits) 0 (valid_aligned _))) := by
    have hnil : Elixir.Cordial.Wire.HTTP2.«encode_settings/2» .nil
        (.bitstring (pack sBits) 0 (valid_aligned _)) =
        .ok (.bitstring (pack sBits) 0 (valid_aligned _)) := rfl
    have hstep2 :
        Elixir.Cordial.Wire.HTTP2.«encode_settings/2»
          (.cons (.tuple #[.atom "max_concurrent_streams", .integer 100]) .nil)
          (.bitstring (pack sBits1) 0 (valid_aligned _)) =
          .ok (.bitstring (pack sBits) 0 (valid_aligned _)) := by
      unfold Elixir.Cordial.Wire.HTTP2.«encode_settings/2»
      simp [Elixir.Cordial.Wire.HTTP2.«setting_id/1», integerSegment, binarySegment_aligned,
        Except.bind, append_bits, hjoin2, hnil]
    unfold Elixir.Cordial.Wire.HTTP2.«settings_frame/1»
    unfold Elixir.Cordial.Wire.HTTP2.«encode_settings/2»
    simp [Elixir.Cordial.Wire.HTTP2.«setting_id/1», integerSegment, binarySegment_aligned,
      Except.bind, append_bits, hjoin1, hstep2, frameTerm]
  have hvsp :
      Elixir.Cordial.Wire.HTTP2.«validate_settings_payload/1»
        (.bitstring (pack sBits) 0 (valid_aligned _)) = .ok (.atom "ok") := by
    have hm1 : matchInteger (.bitstring (pack sBits) 0 (valid_aligned _)) (.integer 16) 1 Bool.false Bool.false =
        some (.integer 4, ofBits (integerBits 1048576 32 Bool.false ++ sBits2)) := by
      rw [← ofBitsAligned sBits (by rw [hsLen])]
      simpa [sBits, sBits1, List.append_assoc] using matchInteger_be_const 4 16 (by decide)
        (integerBits 1048576 32 Bool.false ++ sBits2)
    have hm2 : matchInteger (ofBits (integerBits 1048576 32 Bool.false ++ sBits2))
        (.integer 32) 1 Bool.false Bool.false =
        some (.integer 1048576, .bitstring (pack sBits2) 0 (valid_aligned _)) := by
      rw [← ofBitsAligned sBits2 (by rw [hsLen2])]
      exact matchInteger_be_const 1048576 32 (by decide) sBits2
    have hm3 : matchInteger (.bitstring (pack sBits2) 0 (valid_aligned _))
        (.integer 16) 1 Bool.false Bool.false =
        some (.integer 3, ofBits (integerBits 100 32 Bool.false)) := by
      rw [← ofBitsAligned sBits2 (by rw [hsLen2])]
      exact matchInteger_be_const 3 16 (by decide) (integerBits 100 32 Bool.false)
    have hm4 : matchInteger (ofBits (integerBits 100 32 Bool.false))
        (.integer 32) 1 Bool.false Bool.false =
        some (.integer 100, .bitstring ⟨#[]⟩ 0 (valid_aligned _)) :=
      matchInteger_be_const 100 32 (by decide) []
    have hv1 : Elixir.Cordial.Wire.HTTP2.«validate_setting_value/2» (.atom "initial_window_size") (.integer 1048576) =
        .ok (.atom "ok") := by unfold Elixir.Cordial.Wire.HTTP2.«validate_setting_value/2»; rfl
    have hv2 : Elixir.Cordial.Wire.HTTP2.«validate_setting_value/2» (.atom "max_concurrent_streams") (.integer 100) =
        .ok (.atom "ok") := by unfold Elixir.Cordial.Wire.HTTP2.«validate_setting_value/2»; rfl
    have hne1 := matchEnd_nonempty_ba (pack sBits) (by omega)
    have hne2 := matchEnd_nonempty_ba (pack sBits2) (by omega)
    have hstep2 : Elixir.Cordial.Wire.HTTP2.«validate_settings_payload/1»
        (.bitstring (pack sBits2) 0 (valid_aligned _)) = .ok (.atom "ok") := by
      unfold Elixir.Cordial.Wire.HTTP2.«validate_settings_payload/1»
      simp [hne2, hm3, hm4, matchTail_aligned_ba, Lynx.Term.Bitstring.extract,
        Elixir.Cordial.Wire.HTTP2.«setting_name/1», hv2, validate_settings_empty]
    unfold Elixir.Cordial.Wire.HTTP2.«validate_settings_payload/1»
    simp [hne1, hm1, hm2, matchTail_aligned_ba, Lynx.Term.Bitstring.extract,
      Elixir.Cordial.Wire.HTTP2.«setting_name/1», hv1, hstep2]
  have hvp_s : Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom "settings") (.integer 0)
      (.bitstring (pack sBits) 0 (valid_aligned _)) = .ok (.atom "ok") := by
    unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»
    simp [Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_0_1, hvsp]
  have hs_wire := encode_frame_ok "settings" 4 0 0 (pack sBits)
    (by decide) (by decide) (by omega) rfl rfl (by rw [hsSize]; exact validate_header_length_settings12) hvp_s
  simp only [hsSize, int_cast_12, int_cast_4, int_cast_0] at hs_wire
  let wuBits := integerBits 0 1 Bool.false ++ integerBits 983041 31 Bool.false
  have hwuLen : wuBits.length = 32 := by simp [wuBits]
  have hwuSize : (pack wuBits).size = 4 := by rw [pack_size, hwuLen]
  have hwu_frame :
      Elixir.Cordial.Wire.HTTP2.«window_update_frame/2» (.integer 0) (.integer 983041) =
        .ok (frameTerm "window_update" 0 0 (.bitstring (pack wuBits) 0 (valid_aligned _))) := by
    unfold Elixir.Cordial.Wire.HTTP2.«window_update_frame/2»
    simp [integerSegment, Except.bind, append_bits, wuBits, ofBitsAligned wuBits (by rw [hwuLen]), frameTerm]
  have hvp_wu : Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom "window_update") (.integer 0)
      (.bitstring (pack wuBits) 0 (valid_aligned _)) = .ok (.atom "ok") := by
    have hm1 : matchInteger (.bitstring (pack wuBits) 0 (valid_aligned _)) (.integer 1) 1 Bool.false Bool.false =
        some (.integer 0, ofBits (integerBits 983041 31 Bool.false)) := by
      rw [← ofBitsAligned wuBits (by rw [hwuLen])]
      exact matchInteger_be_const 0 1 (by decide) (integerBits 983041 31 Bool.false)
    have hm2 : matchInteger (ofBits (integerBits 983041 31 Bool.false)) (.integer 31) 1 Bool.false Bool.false =
        some (.integer 983041, .bitstring ⟨#[]⟩ 0 (valid_aligned _)) :=
      matchInteger_be_const 983041 31 (by decide) []
    unfold Elixir.Cordial.Wire.HTTP2.«validate_payload/3»
    simp [hm1, hm2, matchEnd_empty_ba, Lynx.Term.Bitstring.extract]
  have hwu_wire := encode_frame_ok "window_update" 8 0 0 (pack wuBits)
    (by decide) (by decide) (by omega) rfl rfl (by rw [hwuSize]; exact validate_header_length_wu4) hvp_wu
  simp only [hwuSize, int_cast_4, int_cast_8, int_cast_0] at hwu_wire
  unfold Elixir.Cordial.Machine.RemoteXPC.«build_client_preface/0»
  simp [henc_s, hs_wire, hwu_frame, hwu_wire, Elixir.Cordial.Wire.HTTP2.«preface/0»,
    binarySegment_aligned, append_ba, Except.bind]

private theorem chunk_small_data_frame (sid : Nat) (bs : ByteArray) (mf : Nat)
    (hsid : sid = 1 ∨ sid = 3) (hpos : 0 < bs.size) (hsize : bs.size ≤ mf) (hmax : bs.size ≤ 16777215) :
    ∃ out : ByteArray,
      Elixir.Cordial.Machine.RemoteXPC.«chunk_data_frames/4»
        (.integer sid) (.bitstring bs 0 (valid_aligned _)) (.integer mf)
        (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) =
        .ok (.tuple #[.atom "ok", .bitstring out 0 (valid_aligned _)]) := by
  rcases bs with ⟨⟨l⟩⟩
  cases l with
  | nil => simp [ByteArray.size] at hpos
  | cons hd tl =>
    let bs' : ByteArray := ⟨⟨hd :: tl⟩⟩
    have hbs_le : (bs'.size : Int) ≤ mf := by
      change (({ data := { toList := hd :: tl } } : ByteArray).size : Int) ≤ mf
      omega
    have hdf :
        Elixir.Cordial.Wire.HTTP2.«data_frame/2» (.integer sid) (.bitstring bs' 0 (valid_aligned _)) =
          .ok (frameTerm "data" 0 sid (.bitstring bs' 0 (valid_aligned _))) := by
      rcases hsid with rfl | rfl <;> (
        unfold Elixir.Cordial.Wire.HTTP2.«data_frame/2» Elixir.Cordial.Wire.HTTP2.«data_frame/3»
        simp [frameTerm])
    have henc := encode_frame_ok "data" 0 0 sid bs'
      (by decide) (by rcases hsid with rfl | rfl <;> decide) hmax
      rfl (by rcases hsid with rfl | rfl <;> rfl)
      (validate_header_length_data0 bs'.size) (validate_payload_data0 _)
    simp only [int_cast_0] at henc
    refine ⟨frameWire bs'.size 0 0 sid bs', ?_⟩
    rw [Elixir.Cordial.Machine.RemoteXPC.«chunk_data_frames/4».eq_def]
    simp [bs', Lynx.Except.tryWith, hbs_le, hdf, henc,
      binarySegment_aligned, append_empty_left_ba, Except.bind]

private theorem build_xpc_init_nil_is_binary (mf : Nat) (hlo : 16384 ≤ mf) :
    ∃ b : ByteArray,
      Elixir.Cordial.Machine.RemoteXPC.«build_xpc_init_wire/2» (.atom "nil") (.integer mf) =
        .ok (.tuple #[.atom "ok", .bitstring b 0 (valid_aligned _)]) := by
  let dict_list : List UInt8 := u32Bytes 0x0000F000 ++ u32Bytes 4 ++ u32Bytes 0
  let obj_list : List UInt8 := u32Bytes 0x42133742 ++ u32Bytes 5 ++ dict_list
  let b1_list : List UInt8 := u32Bytes 0x29B00B92 ++ u32Bytes 1 ++ u64Bytes 20 ++ u64Bytes 0 ++ obj_list
  let b1 : ByteArray := ⟨b1_list.toArray⟩
  have hb1s : b1.size = 44 := by simp [b1, b1_list, obj_list, dict_list, u32Bytes, u64Bytes, ByteArray.size]
  have henc_dict : Elixir.Cordial.Wire.XPC.«encode_value/3» (.map []) (.integer 0) (.integer 64) =
      .ok (.tuple #[.atom "ok", bin dict_list]) := by
    rw [Elixir.Cordial.Wire.XPC.«encode_value/3».eq_def]
    simp [Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.tryWith,
      is_map_key_empty, Erlang.maps.«to_list/1»]
    rw [Elixir.Cordial.Wire.XPC.«encode_dict/5».eq_def]
    simp [integerSegment_u32_int, binarySegment_aligned, binarySegment_bin, Except.bind,
      append_bin, append_bin_empty, dict_list, List.append_assoc]
  have hb1 :
      Elixir.Cordial.Wire.XPC.«encode_message/3» (.map []) (.integer 0) .nil =
        .ok (.tuple #[.atom "ok", .bitstring b1 0 (valid_aligned _)]) := by
    have hobj : Elixir.Cordial.Wire.XPC.«encode_object/3» (.map []) (.integer 16777216) (.integer 64) =
        .ok (.tuple #[.atom "ok", bin obj_list]) := by
      have hdl : dict_list.length = 12 := by simp [dict_list, u32Bytes]
      unfold Elixir.Cordial.Wire.XPC.«encode_object/3»
      simp [henc_dict, hdl, integerSegment_u32_int, binarySegment_aligned, binarySegment_bin,
        Except.bind, append_bin, obj_list, List.append_assoc]
    have hol : obj_list.length = 20 := by simp [obj_list, dict_list, u32Bytes]
    unfold Elixir.Cordial.Wire.XPC.«encode_message/3» Elixir.Cordial.Wire.XPC.«encode_message/4»
    unfold Elixir.Cordial.Wire.XPC.«resolve_flags/2» Elixir.Cordial.Wire.XPC.«data_payload?/1»
    unfold Elixir.Cordial.Wire.XPC.«reduce_flags/2» Elixir.Cordial.Wire.XPC.«encode_wrapper/4»
    simp [map_size_empty, Lynx.Term.isMember, bor_1_0, hobj, hol,
      integerSegment_u32_int, integerSegment_u64_int, binarySegment_aligned, binarySegment_bin,
      Except.bind, append_bin, b1_list, List.append_assoc]
    rfl
  let b2_list : List UInt8 := u32Bytes 0x29B00B92 ++ u32Bytes 513 ++ u64Bytes 0 ++ u64Bytes 0
  let b2 : ByteArray := ⟨b2_list.toArray⟩
  have hb2s : b2.size = 24 := by simp [b2, b2_list, u32Bytes, u64Bytes, ByteArray.size]
  have hb2 :
      Elixir.Cordial.Wire.XPC.«encode_message/3» (.atom "nil") (.integer 0) (.integer 513) =
        .ok (.tuple #[.atom "ok", .bitstring b2 0 (valid_aligned _)]) := by
    unfold Elixir.Cordial.Wire.XPC.«encode_message/3» Elixir.Cordial.Wire.XPC.«encode_message/4»
    unfold Elixir.Cordial.Wire.XPC.«resolve_flags/2» Elixir.Cordial.Wire.XPC.«encode_wrapper/4»
    simp [integerSegment_u32_int, integerSegment_u64_int, Except.bind, append_bin,
      b2_list, List.append_assoc]
    rfl
  let b3_list : List UInt8 := u32Bytes 0x29B00B92 ++ u32Bytes 0x00400001 ++ u64Bytes 0 ++ u64Bytes 0
  let b3 : ByteArray := ⟨b3_list.toArray⟩
  have hb3s : b3.size = 24 := by simp [b3, b3_list, u32Bytes, u64Bytes, ByteArray.size]
  have hb3 :
      Elixir.Cordial.Wire.XPC.«encode_message/3» (.atom "nil") (.integer 0) (.cons (.atom "init_handshake") .nil) =
        .ok (.tuple #[.atom "ok", .bitstring b3 0 (valid_aligned _)]) := by
    have hbor0 : Erlang.erlang.«bor/2» (.integer 0) (.integer 4194304) = .ok (.integer 4194304) := rfl
    have hbor1 : Erlang.erlang.«bor/2» (.integer 1) (.integer 4194304) = .ok (.integer 4194305) := rfl
    have hred0 : Elixir.Cordial.Wire.XPC.«reduce_flags/2» .nil (.integer 4194304) =
        .ok (.tuple #[.atom "ok", .integer 4194304]) := rfl
    have hred : Elixir.Cordial.Wire.XPC.«reduce_flags/2» (.cons (.atom "init_handshake") .nil) (.integer 0) =
        .ok (.tuple #[.atom "ok", .integer 4194304]) := by
      unfold Elixir.Cordial.Wire.XPC.«reduce_flags/2»
      simp [Elixir.Cordial.Wire.XPC.«flag_bit/1», hbor0, hred0]
    unfold Elixir.Cordial.Wire.XPC.«encode_message/3» Elixir.Cordial.Wire.XPC.«encode_message/4»
    unfold Elixir.Cordial.Wire.XPC.«resolve_flags/2» Elixir.Cordial.Wire.XPC.«data_payload?/1»
    unfold Elixir.Cordial.Wire.XPC.«encode_wrapper/4»
    simp [Lynx.Term.isMember, hred, hbor1, integerSegment_u32_int, integerSegment_u64_int,
      Except.bind, append_bin, b3_list, List.append_assoc]
    rfl
  obtain ⟨h1, hh1eq⟩ := headers_frame_wire_is_binary 1 (Or.inl rfl)
  obtain ⟨h3, hh3eq⟩ := headers_frame_wire_is_binary 3 (Or.inr rfl)
  obtain ⟨c1, hc1⟩ := chunk_small_data_frame 1 b1 mf (Or.inl rfl) (by omega) (by omega) (by omega)
  obtain ⟨c2, hc2⟩ := chunk_small_data_frame 1 b2 mf (Or.inl rfl) (by omega) (by omega) (by omega)
  obtain ⟨c3, hc3⟩ := chunk_small_data_frame 3 b3 mf (Or.inr rfl) (by omega) (by omega) (by omega)
  simp only [int_cast_1, int_cast_3] at hh1eq hh3eq hc1 hc2 hc3
  have hf1 : Elixir.Cordial.Wire.HTTP2.«headers_frame/1» (.integer 1) =
      .ok (frameTerm "headers" 4 1 (.bitstring ⟨#[]⟩ 0 (valid_aligned _))) := rfl
  have hf3 : Elixir.Cordial.Wire.HTTP2.«headers_frame/1» (.integer 3) =
      .ok (frameTerm "headers" 4 3 (.bitstring ⟨#[]⟩ 0 (valid_aligned _))) := rfl
  unfold Elixir.Cordial.Machine.RemoteXPC.«build_xpc_init_wire/2»
  simp [hb1, hb2, hb3, hf1, hf3, hh1eq, hh3eq, hc1, hc2, hc3,
    Elixir.Cordial.Machine.RemoteXPC.«encode_optional_client_handshake/2»,
    binarySegment_aligned, append_ba, Except.bind]

/-! ### Proof 1 & 2: Handshake transitions -/

private theorem step_peer_settings_from_awaiting_settings (mf : Nat)
    (hlo : 16384 ≤ mf) (hhi : mf ≤ 16777215) :
    let payload := pack (settingsPayloadBits mf)
    let wire := Lynx.Term.bitstring (frameWire 6 4 0 0 payload) 0 (valid_aligned _)
    ∃ init_ba : ByteArray,
      Elixir.Cordial.Machine.RemoteXPC.«feed_h2_chunk/2»
        (newState "awaiting_settings" 16384 (.bitstring ⟨#[]⟩ 0 (valid_aligned _))
          (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.bitstring ⟨#[]⟩ 0 (valid_aligned _)))
        wire =
        .ok (.tuple #[
          newState "awaiting_reply" mf (.bitstring ⟨#[]⟩ 0 (valid_aligned _))
            (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.bitstring ⟨#[]⟩ 0 (valid_aligned _)),
          .cons (.tuple #[.atom "send", .bitstring init_ba 0 (valid_aligned _)]) .nil
        ]) := by
  have ⟨_, _, hfeed⟩ := encode_and_feed_settings_max_frame mf hlo hhi
  have hdec := decode_settings_max_frame mf hlo hhi
  simp only [frameTerm] at hdec
  obtain ⟨ack_b, hack⟩ := settings_ack_wire_is_binary
  obtain ⟨init_b, hinit⟩ := build_xpc_init_nil_is_binary mf hlo
  have hclamp :
      Elixir.Cordial.Machine.RemoteXPC.«apply_peer_settings/2»
        (newState "awaiting_settings" 16384 (.bitstring ⟨#[]⟩ 0 (valid_aligned _))
          (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.bitstring ⟨#[]⟩ 0 (valid_aligned _)))
        (.cons (.tuple #[.atom "max_frame_size", .integer mf]) .nil) =
        .ok (newState "awaiting_settings" mf (.bitstring ⟨#[]⟩ 0 (valid_aligned _))
          (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.bitstring ⟨#[]⟩ 0 (valid_aligned _))) := by
    rw [Elixir.Cordial.Machine.RemoteXPC.«apply_peer_settings/2».eq_def]
    simp [newState, show max (mf : Int) 16384 = mf by omega,
      show min (mf : Int) 16777215 = mf by omega,
      Erlang.maps.«update/3», Lynx.Term.mapPut]
    rw [Elixir.Cordial.Machine.RemoteXPC.«apply_peer_settings/2».eq_def]
    rfl
  refine ⟨⟨ack_b.data ++ init_b.data⟩, ?_⟩
  unfold Elixir.Cordial.Machine.RemoteXPC.«feed_h2_chunk/2»
  simp [newState, Lynx.Term.getMapKeys, hfeed, Erlang.maps.«update/3», Lynx.Term.mapPut]
  rw [Elixir.Cordial.Machine.RemoteXPC.«process_frames/3».eq_def]
  simp [Lynx.Term.getMapKeys]
  unfold Elixir.Cordial.Machine.RemoteXPC.«handle_frame/2»
  simp [frameTerm, Lynx.Term.getMapKeys, Elixir.Cordial.Wire.HTTP2.«ack?/1»,
    Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_0_1,
    Elixir.Cordial.Machine.RemoteXPC.«handle_peer_settings/2», hdec,
    Elixir.Cordial.Wire.HTTP2.«settings_ack_frame/0», hack]
  simp only [newState] at hclamp
  rw [hclamp]
  simp [Elixir.Cordial.Machine.RemoteXPC.«on_peer_settings/2»,
    Lynx.Term.getMapKeys, hinit, Erlang.maps.«update/3», Lynx.Term.mapPut,
    binarySegment_aligned, append_ba, list_pp_nil_1, Except.bind, Erlang.lists.«reverse/1»]
  rw [Elixir.Cordial.Machine.RemoteXPC.«process_frames/3».eq_def]
  simp [Lynx.Term.getMapKeys, Erlang.lists.«reverse/1»]

theorem server_first_settings_buffered_until_start (max_frame : Lynx.Term)
    (requires :
      Elixir.Cordial.RemoteXPCLawsTest.«server_first_settings_buffered_until_start:requires/1»
        max_frame = .ok Lynx.Term.true) :
    Elixir.Cordial.RemoteXPCLawsTest.«server_first_settings_buffered_until_start:ensures/1»
      max_frame = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.RemoteXPCLawsTest.«server_first_settings_buffered_until_start:requires/1»] at requires
  rcases requires with ⟨⟨hint, hlo⟩, hhi⟩
  cases max_frame <;> simp [Erlang.erlang.«is_integer/1»] at hint
  rename_i mfi
  simp at hlo hhi
  obtain ⟨mf, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ mfi)
  have hlo' : 16384 ≤ mf := by omega
  have hhi' : mf ≤ 16777215 := by omega
  have ⟨hsf, henc, _⟩ := encode_and_feed_settings_max_frame mf hlo' hhi'
  obtain ⟨pref_b, hpref⟩ := build_client_preface_is_binary
  obtain ⟨init_b, hfeed_step⟩ := step_peer_settings_from_awaiting_settings mf hlo' hhi'
  have hwire_sz : (frameWire 6 4 0 0 (pack (settingsPayloadBits mf))).size = 15 := by
    rw [frameWire_size, settingsPayload_size]
  have hne :
      Erlang.erlang.«==/2»
        (.bitstring (frameWire 6 4 0 0 (pack (settingsPayloadBits mf))) 0 (valid_aligned _))
        (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) = .ok (.atom "false") := by
    simp only [Erlang.erlang.«==/2», Lynx.Term.equal_eq_decide]
    have hneq :
        Lynx.Term.compare
          (Lynx.Term.fuel (.bitstring (frameWire 6 4 0 0 (pack (settingsPayloadBits mf))) 0 (valid_aligned _))
            (.bitstring ⟨#[]⟩ 0 (valid_aligned _)))
          (.bitstring (frameWire 6 4 0 0 (pack (settingsPayloadBits mf))) 0 (valid_aligned _))
          (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) ≠ Ordering.eq := by
      intro heq
      have hba := (Lynx.Term.binary_compare_eq _ _).mp heq
      have hsz := congrArg ByteArray.size hba
      simp [hwire_sz] at hsz
    simp [hneq, Lynx.Term.false]
  have hstep1 :
      Elixir.Cordial.Machine.RemoteXPC.«step/2»
        (newState "idle" 16384 (.bitstring ⟨#[]⟩ 0 (valid_aligned _))
          (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.bitstring ⟨#[]⟩ 0 (valid_aligned _)))
        (.tuple #[.atom "data", .bitstring (frameWire 6 4 0 0 (pack (settingsPayloadBits mf))) 0 (valid_aligned _)]) =
        .ok (.tuple #[
          newState "idle" 16384
            (.bitstring (frameWire 6 4 0 0 (pack (settingsPayloadBits mf))) 0 (valid_aligned _))
            (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.bitstring ⟨#[]⟩ 0 (valid_aligned _)),
          .nil
        ]) := by
    unfold Elixir.Cordial.Machine.RemoteXPC.«step/2»
    simp [newState, Lynx.Term.getMapKeys, binarySegment_aligned, append_empty_left_ba,
      Except.bind, Erlang.maps.«update/3», Lynx.Term.mapPut]
  have hstep2 :
      Elixir.Cordial.Machine.RemoteXPC.«step/2»
        (newState "idle" 16384
          (.bitstring (frameWire 6 4 0 0 (pack (settingsPayloadBits mf))) 0 (valid_aligned _))
          (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.bitstring ⟨#[]⟩ 0 (valid_aligned _)))
        (.tuple #[.atom "start", .atom "nil"]) =
        .ok (.tuple #[
          newState "awaiting_reply" mf (.bitstring ⟨#[]⟩ 0 (valid_aligned _))
            (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.bitstring ⟨#[]⟩ 0 (valid_aligned _)),
          .cons (.tuple #[.atom "send", .bitstring pref_b 0 (valid_aligned _)])
            (.cons (.tuple #[.atom "send", .bitstring init_b 0 (valid_aligned _)]) .nil)
        ]) := by
    unfold Elixir.Cordial.Machine.RemoteXPC.«step/2»
    simp [newState, Lynx.Term.getMapKeys, hpref, Erlang.maps.«update/3», Lynx.Term.mapPut, hne]
    simp only [newState] at hfeed_step
    rw [hfeed_step]
    rfl
  have hnew : Elixir.Cordial.Machine.RemoteXPC.«new/0» =
      .ok (newState "idle" 16384 (.bitstring ⟨#[]⟩ 0 (valid_aligned _))
        (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.bitstring ⟨#[]⟩ 0 (valid_aligned _))) := rfl
  unfold Elixir.Cordial.RemoteXPCLawsTest.«server_first_settings_buffered_until_start:ensures/1»
  simp only [newState] at hnew hstep1 hstep2
  simp [hsf, henc, hnew, hstep1, hstep2, Lynx.Term.getMapKeys]

theorem start_then_settings_transitions_to_awaiting_reply (max_frame : Lynx.Term)
    (requires :
      Elixir.Cordial.RemoteXPCLawsTest.«start_then_settings_transitions_to_awaiting_reply:requires/1»
        max_frame = .ok Lynx.Term.true) :
    Elixir.Cordial.RemoteXPCLawsTest.«start_then_settings_transitions_to_awaiting_reply:ensures/1»
      max_frame = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.RemoteXPCLawsTest.«start_then_settings_transitions_to_awaiting_reply:requires/1»] at requires
  rcases requires with ⟨⟨hint, hlo⟩, hhi⟩
  cases max_frame <;> simp [Erlang.erlang.«is_integer/1»] at hint
  rename_i mfi
  simp at hlo hhi
  obtain ⟨mf, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ mfi)
  have hlo' : 16384 ≤ mf := by omega
  have hhi' : mf ≤ 16777215 := by omega
  have ⟨hsf, henc, _⟩ := encode_and_feed_settings_max_frame mf hlo' hhi'
  obtain ⟨pref_b, hpref⟩ := build_client_preface_is_binary
  obtain ⟨init_b, hfeed_step⟩ := step_peer_settings_from_awaiting_settings mf hlo' hhi'
  have hnew : Elixir.Cordial.Machine.RemoteXPC.«new/0» =
      .ok (newState "idle" 16384 (.bitstring ⟨#[]⟩ 0 (valid_aligned _))
        (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.bitstring ⟨#[]⟩ 0 (valid_aligned _))) := rfl
  have hstep1 :
      Elixir.Cordial.Machine.RemoteXPC.«step/2»
        (newState "idle" 16384 (.bitstring ⟨#[]⟩ 0 (valid_aligned _))
          (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.bitstring ⟨#[]⟩ 0 (valid_aligned _)))
        (.tuple #[.atom "start", .atom "nil"]) =
        .ok (.tuple #[
          newState "awaiting_settings" 16384 (.bitstring ⟨#[]⟩ 0 (valid_aligned _))
            (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.bitstring ⟨#[]⟩ 0 (valid_aligned _)),
          .cons (.tuple #[.atom "send", .bitstring pref_b 0 (valid_aligned _)]) .nil
        ]) := by
    unfold Elixir.Cordial.Machine.RemoteXPC.«step/2»
    simp [newState, Lynx.Term.getMapKeys, hpref, Erlang.maps.«update/3», Lynx.Term.mapPut]
  have hdup1 :
      Elixir.Cordial.Machine.RemoteXPC.«step/2»
        (newState "awaiting_settings" 16384 (.bitstring ⟨#[]⟩ 0 (valid_aligned _))
          (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.bitstring ⟨#[]⟩ 0 (valid_aligned _)))
        (.tuple #[.atom "start", .atom "nil"]) =
        .ok (.tuple #[
          newState "awaiting_settings" 16384 (.bitstring ⟨#[]⟩ 0 (valid_aligned _))
            (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.bitstring ⟨#[]⟩ 0 (valid_aligned _)),
          .cons (.tuple #[.atom "reply", .tuple #[.atom "error",
            .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
              (.atom "__exception__", .atom "true"),
              (.atom "reason", .atom "invalid_state"),
              (.atom "detail", .atom "awaiting_settings")]]]) .nil
        ]) := by
    unfold Elixir.Cordial.Machine.RemoteXPC.«step/2»
    simp [newState, Lynx.Term.getMapKeys, Elixir.Cordial.Error.«new/2»]
  have hstep2 :
      Elixir.Cordial.Machine.RemoteXPC.«step/2»
        (newState "awaiting_settings" 16384 (.bitstring ⟨#[]⟩ 0 (valid_aligned _))
          (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.bitstring ⟨#[]⟩ 0 (valid_aligned _)))
        (.tuple #[.atom "data", .bitstring (frameWire 6 4 0 0 (pack (settingsPayloadBits mf))) 0 (valid_aligned _)]) =
        .ok (.tuple #[
          newState "awaiting_reply" mf (.bitstring ⟨#[]⟩ 0 (valid_aligned _))
            (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.bitstring ⟨#[]⟩ 0 (valid_aligned _)),
          .cons (.tuple #[.atom "send", .bitstring init_b 0 (valid_aligned _)]) .nil
        ]) := by
    unfold Elixir.Cordial.Machine.RemoteXPC.«step/2»
    simp [newState, Lynx.Term.getMapKeys]
    simp only [newState] at hfeed_step
    exact hfeed_step
  have hdup2 :
      Elixir.Cordial.Machine.RemoteXPC.«step/2»
        (newState "awaiting_reply" mf (.bitstring ⟨#[]⟩ 0 (valid_aligned _))
          (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.bitstring ⟨#[]⟩ 0 (valid_aligned _)))
        (.tuple #[.atom "start", .atom "nil"]) =
        .ok (.tuple #[
          newState "awaiting_reply" mf (.bitstring ⟨#[]⟩ 0 (valid_aligned _))
            (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.bitstring ⟨#[]⟩ 0 (valid_aligned _)),
          .cons (.tuple #[.atom "reply", .tuple #[.atom "error",
            .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
              (.atom "__exception__", .atom "true"),
              (.atom "reason", .atom "invalid_state"),
              (.atom "detail", .atom "awaiting_reply")]]]) .nil
        ]) := by
    unfold Elixir.Cordial.Machine.RemoteXPC.«step/2»
    simp [newState, Lynx.Term.getMapKeys, Elixir.Cordial.Error.«new/2»]
  unfold Elixir.Cordial.RemoteXPCLawsTest.«start_then_settings_transitions_to_awaiting_reply:ensures/1»
  simp only [newState] at hnew hstep1 hdup1 hstep2 hdup2
  simp [hnew, hstep1, hdup1, hsf, henc, hstep2, hdup2, Lynx.Term.getMapKeys,
    Elixir.Cordial.Error.«new/2», Erlang.erlang.«=:=/2_self»]

/-! ### Proof 3 & 4: Stream isolation (Streams 1 and 3 independent XPC buffers) -/

private theorem encode_and_feed_data_frame (sid : Nat) (hsid : sid = 1 ∨ sid = 3)
    (bs : ByteArray) (hsize : bs.size ≤ 16777215) :
    let frame := frameTerm "data" 0 sid (.bitstring bs 0 (valid_aligned _))
    let wire := Lynx.Term.bitstring (frameWire bs.size 0 0 sid bs) 0 (valid_aligned _)
    Elixir.Cordial.Wire.HTTP2.«data_frame/2» (.integer sid) (.bitstring bs 0 (valid_aligned _)) = .ok frame ∧
    Elixir.Cordial.Wire.HTTP2.«encode_frame/1» frame = .ok (.tuple #[.atom "ok", wire]) ∧
    Elixir.Cordial.Wire.HTTP2.«feed/3» (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) wire (.integer 16777216) =
      .ok (.tuple #[.atom "ok", .cons frame .nil, .bitstring ⟨#[]⟩ 0 (valid_aligned _)]) := by
  have hdf :
      Elixir.Cordial.Wire.HTTP2.«data_frame/2» (.integer sid) (.bitstring bs 0 (valid_aligned _)) =
        .ok (frameTerm "data" 0 sid (.bitstring bs 0 (valid_aligned _))) := by
    rcases hsid with rfl | rfl <;> (
      unfold Elixir.Cordial.Wire.HTTP2.«data_frame/2» Elixir.Cordial.Wire.HTTP2.«data_frame/3»
      simp [frameTerm])
  have henc := encode_frame_ok "data" 0 0 sid bs
    (by decide) (by rcases hsid with rfl | rfl <;> decide) hsize
    rfl (by rcases hsid with rfl | rfl <;> rfl)
    (validate_header_length_data0 bs.size) (validate_payload_data0 _)
  have hfeed := feed_single_frame_ok "data" 0 0 sid bs
    (by decide) (by decide) (by rcases hsid with rfl | rfl <;> decide) (by omega)
    rfl (by rcases hsid with rfl | rfl <;> rfl)
    (validate_header_length_data0 bs.size) (validate_payload_data0 _)
  simp only [int_cast_0] at henc hfeed
  exact ⟨hdf, henc, hfeed⟩

private theorem track_inbound_credit_s1_pos (k : Nat) (hlt : k + 1 < 262144) :
    Elixir.Cordial.Machine.RemoteXPC.«track_inbound_credit/3» (sortedState "awaiting_reply")
      (.integer 1) (.integer (Int.ofNat (Nat.succ k))) =
      .ok (.tuple #[
        .map [
          (.atom "__struct__", .atom "Elixir.Cordial.Machine.RemoteXPC"),
          (.atom "client_dict", .atom "nil"),
          (.atom "h2_buffer", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
          (.atom "max_frame_size", .integer 16777216),
          (.atom "owed_connection", .integer (k + 1)),
          (.atom "owed_stream_1", .integer (k + 1)),
          (.atom "owed_stream_3", .integer 0),
          (.atom "peer_max_frame", .integer 16384),
          (.atom "phase", .atom "awaiting_reply"),
          (.atom "pre_handshake_data", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
          (.atom "xpc_buffer_1", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
          (.atom "xpc_buffer_3", .bitstring ⟨#[]⟩ 0 (valid_aligned _))
        ],
        .nil
      ]) := by
  unfold Elixir.Cordial.Machine.RemoteXPC.«track_inbound_credit/3»
  split
  · simp_all; omega
  · simp [sortedState, Lynx.Term.getMapKeys, Erlang.maps.«update/3», Lynx.Term.mapPut,
      Elixir.Cordial.Machine.RemoteXPC.«maybe_replenish/1»,
      show ¬ (262144 ≤ ((k : Int) + 1)) by omega]

private theorem track_inbound_credit_s3_pos (f1bytes : ByteArray) (k : Nat)
    (hf1 : f1bytes.size < 24) (hk : k + 1 < 24) :
    Elixir.Cordial.Machine.RemoteXPC.«track_inbound_credit/3»
      (.map [
        (.atom "__struct__", .atom "Elixir.Cordial.Machine.RemoteXPC"),
        (.atom "client_dict", .atom "nil"),
        (.atom "h2_buffer", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
        (.atom "max_frame_size", .integer 16777216),
        (.atom "owed_connection", .integer f1bytes.size),
        (.atom "owed_stream_1", .integer f1bytes.size),
        (.atom "owed_stream_3", .integer 0),
        (.atom "peer_max_frame", .integer 16384),
        (.atom "phase", .atom "awaiting_reply"),
        (.atom "pre_handshake_data", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
        (.atom "xpc_buffer_1", .bitstring f1bytes 0 (valid_aligned _)),
        (.atom "xpc_buffer_3", .bitstring ⟨#[]⟩ 0 (valid_aligned _))
      ])
      (.integer 3) (.integer (Int.ofNat (Nat.succ k))) =
      .ok (.tuple #[
        .map [
          (.atom "__struct__", .atom "Elixir.Cordial.Machine.RemoteXPC"),
          (.atom "client_dict", .atom "nil"),
          (.atom "h2_buffer", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
          (.atom "max_frame_size", .integer 16777216),
          (.atom "owed_connection", .integer (f1bytes.size + (k + 1))),
          (.atom "owed_stream_1", .integer f1bytes.size),
          (.atom "owed_stream_3", .integer (k + 1)),
          (.atom "peer_max_frame", .integer 16384),
          (.atom "phase", .atom "awaiting_reply"),
          (.atom "pre_handshake_data", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
          (.atom "xpc_buffer_1", .bitstring f1bytes 0 (valid_aligned _)),
          (.atom "xpc_buffer_3", .bitstring ⟨#[]⟩ 0 (valid_aligned _))
        ],
        .nil
      ]) := by
  unfold Elixir.Cordial.Machine.RemoteXPC.«track_inbound_credit/3»
  split
  · simp_all
  · simp [Lynx.Term.getMapKeys, Erlang.maps.«update/3», Lynx.Term.mapPut,
      Elixir.Cordial.Machine.RemoteXPC.«maybe_replenish/1»,
      show ¬ (262144 ≤ (f1bytes.size : Int) + ((k : Int) + 1)) by omega,
      show ¬ (262144 ≤ (f1bytes.size : Int)) by omega,
      show ¬ (262144 ≤ ((k : Int) + 1)) by omega]

private theorem step_partial_data_stream1 (frag1 : ByteArray) (hpos : 0 < frag1.size) (hlt : frag1.size < 24) :
    let wire := Lynx.Term.bitstring (frameWire frag1.size 0 0 1 frag1) 0 (valid_aligned _)
    let m1 := Lynx.Term.map [
      (.atom "__struct__", .atom "Elixir.Cordial.Machine.RemoteXPC"),
      (.atom "client_dict", .atom "nil"),
      (.atom "h2_buffer", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
      (.atom "max_frame_size", .integer 16777216),
      (.atom "owed_connection", .integer frag1.size),
      (.atom "owed_stream_1", .integer frag1.size),
      (.atom "owed_stream_3", .integer 0),
      (.atom "peer_max_frame", .integer 16384),
      (.atom "phase", .atom "awaiting_reply"),
      (.atom "pre_handshake_data", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
      (.atom "xpc_buffer_1", .bitstring frag1 0 (valid_aligned _)),
      (.atom "xpc_buffer_3", .bitstring ⟨#[]⟩ 0 (valid_aligned _))
    ]
    Elixir.Cordial.Machine.RemoteXPC.«step/2» (sortedState "awaiting_reply") (.tuple #[.atom "data", wire]) =
      .ok (.tuple #[m1, .nil]) := by
  have ⟨_, _, hfeed⟩ := encode_and_feed_data_frame 1 (Or.inl rfl) frag1 (by omega)
  simp only [int_cast_1] at hfeed
  have htake_more :
      Elixir.Cordial.Wire.XPC.«take_message/2» (.bitstring frag1 0 (valid_aligned _)) (.integer 16777216) =
        .ok (.tuple #[.atom "more", .bitstring frag1 0 (valid_aligned _)]) := by
    unfold Elixir.Cordial.Wire.XPC.«take_message/2»
    simp [show (frag1.size : Int) < 24 by omega]
  obtain ⟨szPrev, hsz⟩ : ∃ n, frag1.size = n + 1 := ⟨frag1.size - 1, by omega⟩
  have hcredit :
      Elixir.Cordial.Machine.RemoteXPC.«track_inbound_credit/3» (sortedState "awaiting_reply")
        (.integer 1) (.integer frag1.size) =
        .ok (.tuple #[
          .map [
            (.atom "__struct__", .atom "Elixir.Cordial.Machine.RemoteXPC"),
            (.atom "client_dict", .atom "nil"),
            (.atom "h2_buffer", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
            (.atom "max_frame_size", .integer 16777216),
            (.atom "owed_connection", .integer frag1.size),
            (.atom "owed_stream_1", .integer frag1.size),
            (.atom "owed_stream_3", .integer 0),
            (.atom "peer_max_frame", .integer 16384),
            (.atom "phase", .atom "awaiting_reply"),
            (.atom "pre_handshake_data", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
            (.atom "xpc_buffer_1", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
            (.atom "xpc_buffer_3", .bitstring ⟨#[]⟩ 0 (valid_aligned _))
          ],
          .nil
        ]) := by
    simpa [hsz] using track_inbound_credit_s1_pos szPrev (by omega)
  simp only [sortedState] at hcredit
  unfold Elixir.Cordial.Machine.RemoteXPC.«step/2»
  simp [sortedState, Lynx.Term.getMapKeys]
  unfold Elixir.Cordial.Machine.RemoteXPC.«feed_h2_chunk/2»
  simp [Lynx.Term.getMapKeys, hfeed, Erlang.maps.«update/3», Lynx.Term.mapPut]
  rw [Elixir.Cordial.Machine.RemoteXPC.«process_frames/3».eq_def]
  simp [Lynx.Term.getMapKeys]
  unfold Elixir.Cordial.Machine.RemoteXPC.«handle_frame/2»
  simp [frameTerm, Lynx.Term.getMapKeys,
    Elixir.Cordial.Wire.HTTP2.«decode_data_payload/1»,
    Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_0_8,
    hcredit,
    Elixir.Cordial.Machine.RemoteXPC.«append_stream_xpc/3»,
    binarySegment_aligned, append_empty_left_ba, Except.bind,
    Erlang.maps.«update/3», Lynx.Term.mapPut, list_pp_nil_0]
  rw [Elixir.Cordial.Machine.RemoteXPC.«drain_stream_xpc/3».eq_def]
  simp [Lynx.Term.getMapKeys, Elixir.Cordial.Machine.RemoteXPC.«stream_xpc_buffer/2»,
    htake_more, list_pp_nil_0,
    Elixir.Cordial.Machine.RemoteXPC.«finish_data_frame/4»,
    Elixir.Cordial.Wire.HTTP2.«end_stream?/1»,
    Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_0_1,
    Lynx.Except.tryWith, Erlang.erlang.«/=/2»,
    Erlang.lists.«reverse/1»]
  rw [Elixir.Cordial.Machine.RemoteXPC.«process_frames/3».eq_def]
  simp [Lynx.Term.getMapKeys, Erlang.lists.«reverse/1»]

private def ctrlList (cid cfl : Nat) : List UInt8 :=
  u32Bytes 0x29B00B92 ++ (u32Bytes cfl ++ (u64Bytes 0 ++ u64Bytes cid))

private def ctrlBa (cid cfl : Nat) : ByteArray :=
  ⟨(ctrlList cid cfl).toArray⟩

private theorem ctrlBa_size (cid cfl : Nat) : (ctrlBa cid cfl).size = 24 := by
  simp [ctrlBa, ctrlList, u32Bytes, u64Bytes, ByteArray.size]

private theorem xpc_ctrl_encode (cid cfl : Nat) (hcid : cid < 2 ^ 64) (hcfl : cfl < 2 ^ 32) :
    Elixir.Cordial.Wire.XPC.«encode_message/3» (.atom "nil") (.integer cid) (.integer cfl) =
      .ok (.tuple #[.atom "ok", .bitstring (ctrlBa cid cfl) 0 (valid_aligned _)]) := by
  unfold Elixir.Cordial.Wire.XPC.«encode_message/3» Elixir.Cordial.Wire.XPC.«encode_message/4»
  unfold Elixir.Cordial.Wire.XPC.«resolve_flags/2» Elixir.Cordial.Wire.XPC.«encode_wrapper/4»
  simp [show (cid : Int) ≤ 18446744073709551615 by omega,
    show (cfl : Int) ≤ 4294967295 by omega,
    integerSegment_u32_int, integerSegment_u64_int,
    Except.bind, append_bin]
  rfl

private def wrapMagicBytes : List UInt8 := u32Bytes 699403154

private theorem matchInteger_wrapMagic (rest : List UInt8) :
    matchInteger (bin (wrapMagicBytes ++ rest)) (.integer 32) 1 Bool.false Bool.true =
      some (.integer 699403154, bin rest) :=
  matchInteger_u32_little 699403154 (by omega) rest

private theorem matchInteger_u64_zero (rest : List UInt8) :
    matchInteger (bin (u64Bytes 0 ++ rest)) (.integer 64) 1 Bool.false Bool.true =
      some (.integer 0, bin rest) :=
  matchInteger_u64_little 0 (by omega) rest

private theorem bin_nil : bin [] = .bitstring ⟨#[]⟩ 0 (valid_aligned _) := rfl

private theorem take_message_ge24 (bs : List UInt8) (m : Int) (hm : 0 ≤ m) (h24 : 24 ≤ bs.length) :
    Elixir.Cordial.Wire.XPC.«take_message/2» (bin bs) (.integer m) =
      Elixir.Cordial.Wire.XPC.«take_wrapper_message/2» (bin bs) (.integer m) := by
  simp [Elixir.Cordial.Wire.XPC.«take_message/2», hm, show ¬ ((bs.length : Int) < 24) by omega]

private theorem matchTail_aligned_list (bs : List UInt8) :
    matchTail (bin bs) (.atom "all") 8 = Bool.true :=
  matchTail_aligned_ba ⟨bs.toArray⟩

private theorem take_wrapper_empty_body (fl mid : Nat) (rest : List UInt8) (m : Int)
    (hfl : fl < 2 ^ 32) (hmid : mid < 2 ^ 64) (hm : 0 ≤ m) :
    Elixir.Cordial.Wire.XPC.«take_message/2»
      (bin (wrapMagicBytes ++ (u32Bytes fl ++ (u64Bytes 0 ++ (u64Bytes mid ++ rest))))) (.integer m) =
      Elixir.Cordial.Wire.XPC.«decode_wrapper_body/5» (.integer fl) (.integer mid) (.integer 0) (bin rest) (.integer m) := by
  have hlen : (wrapMagicBytes ++ (u32Bytes fl ++ (u64Bytes 0 ++ (u64Bytes mid ++ rest)))).length =
      24 + rest.length := by
    simp [wrapMagicBytes, u32Bytes, u64Bytes]; omega
  rw [take_message_ge24 _ m hm (by omega)]
  have hm0 := matchInteger_wrapMagic (u32Bytes fl ++ (u64Bytes 0 ++ (u64Bytes mid ++ rest)))
  have hm1 := matchInteger_u32_little fl hfl (u64Bytes 0 ++ (u64Bytes mid ++ rest))
  have hm2 := matchInteger_u64_zero (u64Bytes mid ++ rest)
  have hm3 := matchInteger_u64_little mid hmid rest
  have hmt := matchTail_aligned_list rest
  simp [Elixir.Cordial.Wire.XPC.«take_wrapper_message/2», hm0, hm1, hm2, hm3, hmt,
    Lynx.Term.Bitstring.extract, show ¬ (m < 0) by omega, show ¬ ((rest.length : Int) < 0) by omega]

private theorem xpc_ctrl_take (cid cfl : Nat) (hcid : cid < 2 ^ 64) (hcfl : cfl < 2 ^ 32) :
    Elixir.Cordial.Wire.XPC.«take_message/2» (.bitstring (ctrlBa cid cfl) 0 (valid_aligned _)) (.integer 16777216) =
      .ok (.tuple #[.atom "ok",
        .map [(.atom "id", .integer cid), (.atom "flags", .integer cfl), (.atom "body", .atom "nil")],
        .bitstring ⟨#[]⟩ 0 (valid_aligned _)]) := by
  have hrew : (.bitstring (ctrlBa cid cfl) 0 (valid_aligned _) : Lynx.Term) =
      bin (wrapMagicBytes ++ (u32Bytes cfl ++ (u64Bytes 0 ++ (u64Bytes cid ++ [])))) := by
    simp [ctrlBa, ctrlList, wrapMagicBytes, bin]
  rw [hrew, take_wrapper_empty_body cfl cid [] 16777216 hcfl hcid (by omega)]
  simp [Elixir.Cordial.Wire.XPC.«decode_wrapper_body/5», bin_nil]

private theorem step_stream3_control_after_stream1 (f1bytes : ByteArray) (cid cfl : Nat)
    (hf1_lt : f1bytes.size < 24) (hcid : cid < 2 ^ 64) (hcfl : cfl < 2 ^ 32) :
    Elixir.Cordial.Machine.RemoteXPC.«step/2»
      (Lynx.Term.map [
        (.atom "__struct__", .atom "Elixir.Cordial.Machine.RemoteXPC"),
        (.atom "client_dict", .atom "nil"),
        (.atom "h2_buffer", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
        (.atom "max_frame_size", .integer 16777216),
        (.atom "owed_connection", .integer f1bytes.size),
        (.atom "owed_stream_1", .integer f1bytes.size),
        (.atom "owed_stream_3", .integer 0),
        (.atom "peer_max_frame", .integer 16384),
        (.atom "phase", .atom "awaiting_reply"),
        (.atom "pre_handshake_data", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
        (.atom "xpc_buffer_1", .bitstring f1bytes 0 (valid_aligned _)),
        (.atom "xpc_buffer_3", .bitstring ⟨#[]⟩ 0 (valid_aligned _))
      ])
      (.tuple #[.atom "data", .bitstring (frameWire (ctrlBa cid cfl).size 0 0 3 (ctrlBa cid cfl)) 0 (valid_aligned _)]) =
      .ok (.tuple #[
        Lynx.Term.map [
          (.atom "__struct__", .atom "Elixir.Cordial.Machine.RemoteXPC"),
          (.atom "client_dict", .atom "nil"),
          (.atom "h2_buffer", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
          (.atom "max_frame_size", .integer 16777216),
          (.atom "owed_connection", .integer (f1bytes.size + 24)),
          (.atom "owed_stream_1", .integer f1bytes.size),
          (.atom "owed_stream_3", .integer 24),
          (.atom "peer_max_frame", .integer 16384),
          (.atom "phase", .atom "awaiting_reply"),
          (.atom "pre_handshake_data", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
          (.atom "xpc_buffer_1", .bitstring f1bytes 0 (valid_aligned _)),
          (.atom "xpc_buffer_3", .bitstring ⟨#[]⟩ 0 (valid_aligned _))
        ],
        .nil
      ]) := by
  have hctrl_size := ctrlBa_size cid cfl
  have hxpc_take := xpc_ctrl_take cid cfl hcid hcfl
  have ⟨_, _, hfeed3⟩ := encode_and_feed_data_frame 3 (Or.inr rfl) (ctrlBa cid cfl) (by omega)
  simp only [int_cast_3] at hfeed3
  have hempty_more :
      Elixir.Cordial.Wire.XPC.«take_message/2» (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.integer 16777216) =
        .ok (.tuple #[.atom "more", .bitstring ⟨#[]⟩ 0 (valid_aligned _)]) := by
    unfold Elixir.Cordial.Wire.XPC.«take_message/2»
    simp
  unfold Elixir.Cordial.Machine.RemoteXPC.«step/2»
  simp [Lynx.Term.getMapKeys]
  unfold Elixir.Cordial.Machine.RemoteXPC.«feed_h2_chunk/2»
  simp [Lynx.Term.getMapKeys, hfeed3, Erlang.maps.«update/3», Lynx.Term.mapPut]
  rw [Elixir.Cordial.Machine.RemoteXPC.«process_frames/3».eq_def]
  simp [Lynx.Term.getMapKeys]
  unfold Elixir.Cordial.Machine.RemoteXPC.«handle_frame/2»
  simp [frameTerm, Lynx.Term.getMapKeys, hctrl_size,
    Elixir.Cordial.Wire.HTTP2.«decode_data_payload/1»,
    Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_0_8,
    Elixir.Cordial.Machine.RemoteXPC.«track_inbound_credit/3»,
    Elixir.Cordial.Machine.RemoteXPC.«maybe_replenish/1»,
    show ¬ (262144 ≤ (f1bytes.size : Int) + 24) by omega,
    show ¬ (262144 ≤ (f1bytes.size : Int)) by omega,
    Elixir.Cordial.Machine.RemoteXPC.«append_stream_xpc/3»,
    binarySegment_aligned, append_empty_left_ba, Except.bind,
    Erlang.maps.«update/3», Lynx.Term.mapPut]
  rw [Elixir.Cordial.Machine.RemoteXPC.«drain_stream_xpc/3».eq_def]
  simp [Lynx.Term.getMapKeys, Elixir.Cordial.Machine.RemoteXPC.«stream_xpc_buffer/2»,
    hxpc_take, Elixir.Cordial.Machine.RemoteXPC.«put_stream_xpc_buffer/3»,
    Elixir.Cordial.Machine.RemoteXPC.«handle_xpc_message/2»,
    Erlang.maps.«update/3», Lynx.Term.mapPut, list_pp_nil_0, Erlang.lists.«reverse/1»]
  rw [Elixir.Cordial.Machine.RemoteXPC.«drain_stream_xpc/3».eq_def]
  simp [Lynx.Term.getMapKeys, Elixir.Cordial.Machine.RemoteXPC.«stream_xpc_buffer/2»,
    hempty_more, list_pp_nil_0,
    Elixir.Cordial.Machine.RemoteXPC.«finish_data_frame/4»,
    Elixir.Cordial.Wire.HTTP2.«end_stream?/1»,
    Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_0_1,
    Lynx.Except.tryWith, Erlang.erlang.«/=/2»,
    Erlang.lists.«reverse/1»]
  rw [Elixir.Cordial.Machine.RemoteXPC.«process_frames/3».eq_def]
  simp [Lynx.Term.getMapKeys, Erlang.lists.«reverse/1»]

theorem stream_isolation_preserves_stream1_across_stream3_control
    (frag1 ctrl_id ctrl_flags : Lynx.Term)
    (requires :
      Elixir.Cordial.RemoteXPCLawsTest.«stream_isolation_preserves_stream1_across_stream3_control:requires/3»
        frag1 ctrl_id ctrl_flags = .ok Lynx.Term.true) :
    Elixir.Cordial.RemoteXPCLawsTest.«stream_isolation_preserves_stream1_across_stream3_control:ensures/3»
      frag1 ctrl_id ctrl_flags = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.RemoteXPCLawsTest.«stream_isolation_preserves_stream1_across_stream3_control:requires/3»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨hf_bin, hf_pos⟩, hf_lt⟩, hid_int⟩, hid_0⟩, hid_max⟩, hfl_int⟩, hfl_0⟩, hfl_max⟩
  cases frag1 <;> simp [Erlang.erlang.«is_binary/1»] at hf_bin
  rename_i f1bytes f1trail f1valid
  have hf1t0 : f1trail = 0 := by
    rcases f1trail with ⟨tr, htr⟩
    cases tr with | zero => rfl | succ _ => simp at hf_bin
  subst hf1t0
  cases ctrl_id <;> simp [Erlang.erlang.«is_integer/1»] at hid_int
  rename_i cid_i
  cases ctrl_flags <;> simp [Erlang.erlang.«is_integer/1»] at hfl_int
  rename_i cfl_i
  simp at hf_pos hf_lt hid_0 hid_max hfl_0 hfl_max
  obtain ⟨cid, rfl⟩ := Int.eq_ofNat_of_zero_le hid_0
  obtain ⟨cfl, rfl⟩ := Int.eq_ofNat_of_zero_le hfl_0
  have hf1_pos : 0 < f1bytes.size := ba_size_pos_of_ne_empty hf_pos
  have hf1_lt : f1bytes.size < 24 := by omega
  have hcid_lt : cid < 2 ^ 64 := by omega
  have hcfl_lt : cfl < 2 ^ 32 := by omega
  have hctrl_size := ctrlBa_size cid cfl
  have hxpc_enc := xpc_ctrl_encode cid cfl hcid_lt hcfl_lt
  have ⟨hdf1, henc1, _⟩ := encode_and_feed_data_frame 1 (Or.inl rfl) f1bytes (by omega)
  have ⟨hdf3, henc3, _⟩ := encode_and_feed_data_frame 3 (Or.inr rfl) (ctrlBa cid cfl) (by omega)
  simp only [int_cast_1, int_cast_3] at hdf1 henc1 hdf3 henc3
  have hstep1 := step_partial_data_stream1 f1bytes hf1_pos hf1_lt
  have hstep2 := step_stream3_control_after_stream1 f1bytes cid cfl hf1_lt hcid_lt hcfl_lt
  have hv : Lynx.Term.bitstring f1bytes 0 f1valid = Lynx.Term.bitstring f1bytes 0 (valid_aligned _) := rfl
  unfold Elixir.Cordial.RemoteXPCLawsTest.«stream_isolation_preserves_stream1_across_stream3_control:ensures/3»
  simp only [sortedState] at hstep1
  simp [hv, hdf1, henc1, hxpc_enc, hdf3, henc3, hstep1, hstep2,
    Lynx.Term.getMapKeys, Erlang.erlang.«=:=/2_self»]

theorem stream_isolation_independent_partial_buffers (frag1 frag3 : Lynx.Term)
    (requires :
      Elixir.Cordial.RemoteXPCLawsTest.«stream_isolation_independent_partial_buffers:requires/2»
        frag1 frag3 = .ok Lynx.Term.true) :
    Elixir.Cordial.RemoteXPCLawsTest.«stream_isolation_independent_partial_buffers:ensures/2»
      frag1 frag3 = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.RemoteXPCLawsTest.«stream_isolation_independent_partial_buffers:requires/2»] at requires
  rcases requires with ⟨⟨⟨⟨⟨hf1_bin, hf1_pos⟩, hf1_lt⟩, hf3_bin⟩, hf3_pos⟩, hf3_lt⟩
  cases frag1 <;> simp [Erlang.erlang.«is_binary/1»] at hf1_bin
  rename_i f1bytes f1trail f1valid
  have hf1t0 : f1trail = 0 := by
    rcases f1trail with ⟨tr, htr⟩
    cases tr with | zero => rfl | succ _ => simp at hf1_bin
  subst hf1t0
  cases frag3 <;> simp [Erlang.erlang.«is_binary/1»] at hf3_bin
  rename_i f3bytes f3trail f3valid
  have hf3t0 : f3trail = 0 := by
    rcases f3trail with ⟨tr, htr⟩
    cases tr with | zero => rfl | succ _ => simp at hf3_bin
  subst hf3t0
  simp at hf1_pos hf1_lt hf3_pos hf3_lt
  have hf1_pos : 0 < f1bytes.size := ba_size_pos_of_ne_empty hf1_pos
  have hf3_pos : 0 < f3bytes.size := ba_size_pos_of_ne_empty hf3_pos
  have ⟨hdf1, henc1, _⟩ := encode_and_feed_data_frame 1 (Or.inl rfl) f1bytes (by omega)
  have ⟨hdf3, henc3, hfeed3⟩ := encode_and_feed_data_frame 3 (Or.inr rfl) f3bytes (by omega)
  simp only [int_cast_1, int_cast_3] at hdf1 henc1 hdf3 henc3 hfeed3
  have hstep1 := step_partial_data_stream1 f1bytes hf1_pos (by omega)
  obtain ⟨sz3Prev, hsz3⟩ : ∃ n, f3bytes.size = n + 1 := ⟨f3bytes.size - 1, by omega⟩
  have hcredit3 :
      Elixir.Cordial.Machine.RemoteXPC.«track_inbound_credit/3»
        (.map [
          (.atom "__struct__", .atom "Elixir.Cordial.Machine.RemoteXPC"),
          (.atom "client_dict", .atom "nil"),
          (.atom "h2_buffer", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
          (.atom "max_frame_size", .integer 16777216),
          (.atom "owed_connection", .integer f1bytes.size),
          (.atom "owed_stream_1", .integer f1bytes.size),
          (.atom "owed_stream_3", .integer 0),
          (.atom "peer_max_frame", .integer 16384),
          (.atom "phase", .atom "awaiting_reply"),
          (.atom "pre_handshake_data", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
          (.atom "xpc_buffer_1", .bitstring f1bytes 0 (valid_aligned _)),
          (.atom "xpc_buffer_3", .bitstring ⟨#[]⟩ 0 (valid_aligned _))
        ])
        (.integer 3) (.integer f3bytes.size) =
        .ok (.tuple #[
          .map [
            (.atom "__struct__", .atom "Elixir.Cordial.Machine.RemoteXPC"),
            (.atom "client_dict", .atom "nil"),
            (.atom "h2_buffer", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
            (.atom "max_frame_size", .integer 16777216),
            (.atom "owed_connection", .integer (f1bytes.size + f3bytes.size)),
            (.atom "owed_stream_1", .integer f1bytes.size),
            (.atom "owed_stream_3", .integer f3bytes.size),
            (.atom "peer_max_frame", .integer 16384),
            (.atom "phase", .atom "awaiting_reply"),
            (.atom "pre_handshake_data", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
            (.atom "xpc_buffer_1", .bitstring f1bytes 0 (valid_aligned _)),
            (.atom "xpc_buffer_3", .bitstring ⟨#[]⟩ 0 (valid_aligned _))
          ],
          .nil
        ]) := by
    simpa [hsz3] using track_inbound_credit_s3_pos f1bytes sz3Prev (by omega) (by omega)
  have htake3_more :
      Elixir.Cordial.Wire.XPC.«take_message/2» (.bitstring f3bytes 0 (valid_aligned _)) (.integer 16777216) =
        .ok (.tuple #[.atom "more", .bitstring f3bytes 0 (valid_aligned _)]) := by
    unfold Elixir.Cordial.Wire.XPC.«take_message/2»
    simp [show (f3bytes.size : Int) < 24 by omega]
  have hstep2 :
      Elixir.Cordial.Machine.RemoteXPC.«step/2»
        (Lynx.Term.map [
          (.atom "__struct__", .atom "Elixir.Cordial.Machine.RemoteXPC"),
          (.atom "client_dict", .atom "nil"),
          (.atom "h2_buffer", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
          (.atom "max_frame_size", .integer 16777216),
          (.atom "owed_connection", .integer f1bytes.size),
          (.atom "owed_stream_1", .integer f1bytes.size),
          (.atom "owed_stream_3", .integer 0),
          (.atom "peer_max_frame", .integer 16384),
          (.atom "phase", .atom "awaiting_reply"),
          (.atom "pre_handshake_data", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
          (.atom "xpc_buffer_1", .bitstring f1bytes 0 (valid_aligned _)),
          (.atom "xpc_buffer_3", .bitstring ⟨#[]⟩ 0 (valid_aligned _))
        ])
        (.tuple #[.atom "data", .bitstring (frameWire f3bytes.size 0 0 3 f3bytes) 0 (valid_aligned _)]) =
        .ok (.tuple #[
          Lynx.Term.map [
            (.atom "__struct__", .atom "Elixir.Cordial.Machine.RemoteXPC"),
            (.atom "client_dict", .atom "nil"),
            (.atom "h2_buffer", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
            (.atom "max_frame_size", .integer 16777216),
            (.atom "owed_connection", .integer (f1bytes.size + f3bytes.size)),
            (.atom "owed_stream_1", .integer f1bytes.size),
            (.atom "owed_stream_3", .integer f3bytes.size),
            (.atom "peer_max_frame", .integer 16384),
            (.atom "phase", .atom "awaiting_reply"),
            (.atom "pre_handshake_data", .bitstring ⟨#[]⟩ 0 (valid_aligned _)),
            (.atom "xpc_buffer_1", .bitstring f1bytes 0 (valid_aligned _)),
            (.atom "xpc_buffer_3", .bitstring f3bytes 0 (valid_aligned _))
          ],
          .nil
        ]) := by
    unfold Elixir.Cordial.Machine.RemoteXPC.«step/2»
    simp [Lynx.Term.getMapKeys]
    unfold Elixir.Cordial.Machine.RemoteXPC.«feed_h2_chunk/2»
    simp [Lynx.Term.getMapKeys, hfeed3, Erlang.maps.«update/3», Lynx.Term.mapPut]
    rw [Elixir.Cordial.Machine.RemoteXPC.«process_frames/3».eq_def]
    simp [Lynx.Term.getMapKeys]
    unfold Elixir.Cordial.Machine.RemoteXPC.«handle_frame/2»
    simp [frameTerm, Lynx.Term.getMapKeys,
      Elixir.Cordial.Wire.HTTP2.«decode_data_payload/1»,
      Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_0_8,
      hcredit3,
      Elixir.Cordial.Machine.RemoteXPC.«append_stream_xpc/3»,
      binarySegment_aligned, append_empty_left_ba, Except.bind,
      Erlang.maps.«update/3», Lynx.Term.mapPut, list_pp_nil_0]
    rw [Elixir.Cordial.Machine.RemoteXPC.«drain_stream_xpc/3».eq_def]
    simp [Lynx.Term.getMapKeys, Elixir.Cordial.Machine.RemoteXPC.«stream_xpc_buffer/2»,
      htake3_more, list_pp_nil_0,
      Elixir.Cordial.Machine.RemoteXPC.«finish_data_frame/4»,
      Elixir.Cordial.Wire.HTTP2.«end_stream?/1»,
      Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_0_1,
      Lynx.Except.tryWith, Erlang.erlang.«/=/2»,
      Erlang.lists.«reverse/1»]
    rw [Elixir.Cordial.Machine.RemoteXPC.«process_frames/3».eq_def]
    simp [Lynx.Term.getMapKeys, Erlang.lists.«reverse/1»]
  have hv1 : Lynx.Term.bitstring f1bytes 0 f1valid = Lynx.Term.bitstring f1bytes 0 (valid_aligned _) := rfl
  have hv3 : Lynx.Term.bitstring f3bytes 0 f3valid = Lynx.Term.bitstring f3bytes 0 (valid_aligned _) := rfl
  unfold Elixir.Cordial.RemoteXPCLawsTest.«stream_isolation_independent_partial_buffers:ensures/2»
  simp only [sortedState] at hstep1
  simp [hv1, hv3, hdf1, henc1, hdf3, henc3, hstep1, hstep2,
    Lynx.Term.getMapKeys, Erlang.erlang.«=:=/2_self»]

/-! ### Proof 5: GOAWAY and RST_STREAM terminal errors -/

private theorem encode_and_feed_goaway (lsid ec : Nat) (hlsid : lsid ≤ 0x7FFFFFFF) (hec : ec ≤ 0xFFFFFFFF) :
    let payloadBits := integerBits 0 1 Bool.false ++ (integerBits (lsid : Int) 31 Bool.false ++ integerBits (ec : Int) 32 Bool.false)
    let payload := pack payloadBits
    let frame := frameTerm "goaway" 0 0 (.bitstring payload 0 (valid_aligned _))
    let wire := Lynx.Term.bitstring (frameWire 8 7 0 0 payload) 0 (valid_aligned _)
    Elixir.Cordial.Wire.HTTP2.«goaway_frame/2» (.integer lsid) (.integer ec) = .ok frame ∧
    Elixir.Cordial.Wire.HTTP2.«encode_frame/1» frame = .ok (.tuple #[.atom "ok", wire]) ∧
    Elixir.Cordial.Wire.HTTP2.«feed/3» (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) wire (.integer 16777216) =
      .ok (.tuple #[.atom "ok", .cons frame .nil, .bitstring ⟨#[]⟩ 0 (valid_aligned _)]) ∧
    Elixir.Cordial.Wire.HTTP2.«decode_goaway/1» frame =
      .ok (.tuple #[.atom "ok", .map [
        (.atom "last_stream_id", .integer lsid),
        (.atom "error_code", .integer ec),
        (.atom "debug_data", .bitstring ⟨#[]⟩ 0 (valid_aligned _))
      ]]) := by
  let payloadBits := integerBits 0 1 Bool.false ++
    (integerBits (lsid : Int) 31 Bool.false ++ integerBits (ec : Int) 32 Bool.false)
  have hplen : payloadBits.length = 64 := by simp [payloadBits]
  have hpsize : (pack payloadBits).size = 8 := by rw [pack_size, hplen]
  have hgf :
      Elixir.Cordial.Wire.HTTP2.«goaway_frame/2» (.integer lsid) (.integer ec) =
        .ok (frameTerm "goaway" 0 0 (.bitstring (pack payloadBits) 0 (valid_aligned _))) := by
    have hpb :
        Except.bind (integerSegment (.integer 0) (.integer 1) 1 Bool.false) (fun s0 =>
          Except.bind (Except.bind (integerSegment (.integer lsid) (.integer 31) 1 Bool.false) (fun s1 =>
            Except.bind (Except.bind (integerSegment (.integer ec) (.integer 32) 1 Bool.false) (fun s2 =>
              Except.bind (binarySegment (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) (.atom "all") 8) (fun t =>
                append s2 t)))
              (fun t => append s1 t)))
            (fun t => append s0 t)) =
          .ok (.bitstring (pack payloadBits) 0 (valid_aligned _)) := by
      have hempty : ofBits [] = .bitstring ⟨#[]⟩ 0 (valid_aligned _) := rfl
      simp only [binarySegment_aligned]
      rw [← hempty]
      simp [integerSegment, Except.bind, append_bits, List.append_nil]
      exact ofBitsAligned payloadBits (by rw [hplen])
    unfold Elixir.Cordial.Wire.HTTP2.«goaway_frame/2» Elixir.Cordial.Wire.HTTP2.«goaway_frame/3»
    simp [show (lsid : Int) ≤ 2147483647 by omega, show (ec : Int) ≤ 4294967295 by omega,
      hpb, frameTerm]
  have henc := encode_frame_ok "goaway" 7 0 0 (pack payloadBits)
    (by decide) (by decide) (by omega) rfl rfl (by rw [hpsize]; exact validate_header_length_goaway8) (validate_payload_goaway _)
  have hfeed := feed_single_frame_ok "goaway" 7 0 0 (pack payloadBits)
    (by decide) (by decide) (by decide) (by omega) rfl rfl (by rw [hpsize]; exact validate_header_length_goaway8) (validate_payload_goaway _)
  simp only [hpsize, int_cast_8, int_cast_7, int_cast_4, int_cast_3, int_cast_0] at henc hfeed
  have hpm1 :
      matchInteger (.bitstring (pack payloadBits) 0 (valid_aligned _)) (.integer 1) 1 Bool.false Bool.false =
        some (.integer 0, ofBits (integerBits (lsid : Int) 31 Bool.false ++ integerBits (ec : Int) 32 Bool.false)) := by
    rw [← ofBitsAligned payloadBits (by rw [hplen])]
    exact matchInteger_be_const 0 1 (by decide) (integerBits (lsid : Int) 31 Bool.false ++ integerBits (ec : Int) 32 Bool.false)
  have hpm2 :
      matchInteger (ofBits (integerBits (lsid : Int) 31 Bool.false ++ integerBits (ec : Int) 32 Bool.false))
        (.integer 31) 1 Bool.false Bool.false =
        some (.integer lsid, ofBits (integerBits (ec : Int) 32 Bool.false)) :=
    matchInteger_be_const lsid 31 (by omega) (integerBits (ec : Int) 32 Bool.false)
  have hpm3 :
      matchInteger (ofBits (integerBits (ec : Int) 32 Bool.false)) (.integer 32) 1 Bool.false Bool.false =
        some (.integer ec, .bitstring ⟨#[]⟩ 0 (valid_aligned _)) :=
    matchInteger_be_const ec 32 (by omega) []
  have hdec :
      Elixir.Cordial.Wire.HTTP2.«decode_goaway/1»
        (frameTerm "goaway" 0 0 (.bitstring (pack payloadBits) 0 (valid_aligned _))) =
        .ok (.tuple #[.atom "ok", .map [
          (.atom "last_stream_id", .integer lsid),
          (.atom "error_code", .integer ec),
          (.atom "debug_data", .bitstring ⟨#[]⟩ 0 (valid_aligned _))
        ]]) := by
    unfold Elixir.Cordial.Wire.HTTP2.«decode_goaway/1»
    simp [frameTerm, Lynx.Term.getMapKeys, hpm1, hpm2, hpm3, matchTail_aligned_ba,
      Lynx.Term.Bitstring.extract]
  exact ⟨hgf, henc, hfeed, hdec⟩

private theorem encode_and_feed_rst_stream (sid ec : Nat) (hsid : sid = 1 ∨ sid = 3 ∨ sid = 5)
    (hec : ec ≤ 0xFFFFFFFF) :
    let payloadBits := integerBits (ec : Int) 32 Bool.false
    let payload := pack payloadBits
    let frame := frameTerm "rst_stream" 0 sid (.bitstring payload 0 (valid_aligned _))
    let wire := Lynx.Term.bitstring (frameWire 4 3 0 sid payload) 0 (valid_aligned _)
    Elixir.Cordial.Wire.HTTP2.«rst_stream_frame/2» (.integer sid) (.integer ec) = .ok frame ∧
    Elixir.Cordial.Wire.HTTP2.«encode_frame/1» frame = .ok (.tuple #[.atom "ok", wire]) ∧
    Elixir.Cordial.Wire.HTTP2.«feed/3» (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) wire (.integer 16777216) =
      .ok (.tuple #[.atom "ok", .cons frame .nil, .bitstring ⟨#[]⟩ 0 (valid_aligned _)]) ∧
    Elixir.Cordial.Wire.HTTP2.«decode_rst_stream/1» frame = .ok (.tuple #[.atom "ok", .integer ec]) := by
  let payloadBits := integerBits (ec : Int) 32 Bool.false
  have hplen : payloadBits.length = 32 := by simp [payloadBits]
  have hpsize : (pack payloadBits).size = 4 := by rw [pack_size, hplen]
  have hrf :
      Elixir.Cordial.Wire.HTTP2.«rst_stream_frame/2» (.integer sid) (.integer ec) =
        .ok (frameTerm "rst_stream" 0 sid (.bitstring (pack payloadBits) 0 (valid_aligned _))) := by
    rcases hsid with rfl | rfl | rfl <;> (
      unfold Elixir.Cordial.Wire.HTTP2.«rst_stream_frame/2»
      simp [frameTerm, show (ec : Int) ≤ 4294967295 by omega, integerSegment,
        ofBitsAligned payloadBits (by rw [hplen]), payloadBits])
  have hvsid : Elixir.Cordial.Wire.HTTP2.«validate_stream_id/2» (.atom "rst_stream") (.integer sid) = .ok (.atom "ok") := by
    rcases hsid with rfl | rfl | rfl <;> rfl
  have henc := encode_frame_ok "rst_stream" 3 0 sid (pack payloadBits)
    (by decide) (by rcases hsid with rfl | rfl | rfl <;> decide) (by omega)
    rfl hvsid (by rw [hpsize]; exact validate_header_length_rst4) (validate_payload_rst _)
  have hfeed := feed_single_frame_ok "rst_stream" 3 0 sid (pack payloadBits)
    (by decide) (by decide) (by rcases hsid with rfl | rfl | rfl <;> decide) (by omega)
    rfl hvsid (by rw [hpsize]; exact validate_header_length_rst4) (validate_payload_rst _)
  simp only [hpsize, int_cast_8, int_cast_7, int_cast_4, int_cast_3, int_cast_0] at henc hfeed
  have hmp :
      matchInteger (.bitstring (pack payloadBits) 0 (valid_aligned _)) (.integer 32) 1 Bool.false Bool.false =
        some (.integer ec, .bitstring ⟨#[]⟩ 0 (valid_aligned _)) := by
    rw [← ofBitsAligned payloadBits (by rw [hplen])]
    exact matchInteger_be_const ec 32 (by omega) []
  have hdec :
      Elixir.Cordial.Wire.HTTP2.«decode_rst_stream/1»
        (frameTerm "rst_stream" 0 sid (.bitstring (pack payloadBits) 0 (valid_aligned _))) =
        .ok (.tuple #[.atom "ok", .integer ec]) := by
    rcases hsid with rfl | rfl | rfl <;> (
      unfold Elixir.Cordial.Wire.HTTP2.«decode_rst_stream/1»
      simp [frameTerm, Lynx.Term.getMapKeys, hmp, matchEnd_empty_ba, Lynx.Term.Bitstring.extract])
  exact ⟨hrf, henc, hfeed, hdec⟩

private theorem step_goaway_closes (ph : String) (hph : ph = "awaiting_settings" ∨ ph = "awaiting_reply")
    (lsid ec : Nat) (hlsid : lsid ≤ 0x7FFFFFFF) (hec : ec ≤ 0xFFFFFFFF) :
    let payloadBits := integerBits 0 1 Bool.false ++ (integerBits (lsid : Int) 31 Bool.false ++ integerBits (ec : Int) 32 Bool.false)
    let wire := Lynx.Term.bitstring (frameWire 8 7 0 0 (pack payloadBits)) 0 (valid_aligned _)
    Elixir.Cordial.Machine.RemoteXPC.«step/2» (litState ph) (.tuple #[.atom "data", wire]) =
      .ok (.tuple #[litState "closed",
        .cons (.tuple #[.atom "reply", .tuple #[.atom "error",
          .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
            (.atom "__exception__", .atom "true"),
            (.atom "reason", .atom "xpc_error"),
            (.atom "detail", .tuple #[.atom "goaway",
              .map [(.atom "last_stream_id", .integer lsid),
                (.atom "error_code", .integer ec),
                (.atom "debug_data", .bitstring ⟨#[]⟩ 0 (valid_aligned _))]])]]])
          (.cons (.atom "close") .nil)]) := by
  have ⟨_, _, hgfeed, hgdec⟩ := encode_and_feed_goaway lsid ec hlsid hec
  simp only [frameTerm] at hgdec
  rcases hph with rfl | rfl <;> (
    unfold Elixir.Cordial.Machine.RemoteXPC.«step/2»
    simp [litState, Lynx.Term.getMapKeys]
    unfold Elixir.Cordial.Machine.RemoteXPC.«feed_h2_chunk/2»
    simp [Lynx.Term.getMapKeys, hgfeed, Erlang.maps.«update/3», Lynx.Term.mapPut]
    rw [Elixir.Cordial.Machine.RemoteXPC.«process_frames/3».eq_def]
    simp [Lynx.Term.getMapKeys]
    unfold Elixir.Cordial.Machine.RemoteXPC.«handle_frame/2»
    simp [frameTerm, Lynx.Term.getMapKeys, hgdec,
      Elixir.Cordial.Machine.RemoteXPC.«fail_and_close/2»,
      Elixir.Cordial.Machine.RemoteXPC.«closed/1»,
      Elixir.Cordial.Error.«new/2»,
      Erlang.maps.«update/3», Lynx.Term.mapPut, list_pp_nil_2, Erlang.lists.«reverse/1»]
    rw [Elixir.Cordial.Machine.RemoteXPC.«process_frames/3».eq_def]
    simp [Lynx.Term.getMapKeys, Erlang.lists.«reverse/1»])

private theorem step_rst_control_closes (ph : String) (hph : ph = "awaiting_settings" ∨ ph = "awaiting_reply")
    (sid ec : Nat) (hsid : sid = 1 ∨ sid = 3) (hec : ec ≤ 0xFFFFFFFF) :
    let wire := Lynx.Term.bitstring (frameWire 4 3 0 sid (pack (integerBits (ec : Int) 32 Bool.false))) 0 (valid_aligned _)
    Elixir.Cordial.Machine.RemoteXPC.«step/2» (litState ph) (.tuple #[.atom "data", wire]) =
      .ok (.tuple #[litState "closed",
        .cons (.tuple #[.atom "reply", .tuple #[.atom "error",
          .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
            (.atom "__exception__", .atom "true"),
            (.atom "reason", .atom "xpc_error"),
            (.atom "detail", .tuple #[.atom "rst_stream", .integer sid, .integer ec])]]])
          (.cons (.atom "close") .nil)]) := by
  have ⟨_, _, hrfeed, hrdec⟩ := encode_and_feed_rst_stream sid ec (by rcases hsid with rfl | rfl <;> simp) hec
  simp only [frameTerm] at hrdec
  rcases hph with rfl | rfl <;> rcases hsid with rfl | rfl <;> (
    simp only [int_cast_1, int_cast_3] at hrfeed hrdec
    unfold Elixir.Cordial.Machine.RemoteXPC.«step/2»
    simp [litState, Lynx.Term.getMapKeys]
    unfold Elixir.Cordial.Machine.RemoteXPC.«feed_h2_chunk/2»
    simp [Lynx.Term.getMapKeys, hrfeed, Erlang.maps.«update/3», Lynx.Term.mapPut]
    rw [Elixir.Cordial.Machine.RemoteXPC.«process_frames/3».eq_def]
    simp [Lynx.Term.getMapKeys]
    unfold Elixir.Cordial.Machine.RemoteXPC.«handle_frame/2»
    simp [frameTerm, Lynx.Term.getMapKeys, hrdec,
      Elixir.Cordial.Machine.RemoteXPC.«fail_and_close/2»,
      Elixir.Cordial.Machine.RemoteXPC.«closed/1»,
      Elixir.Cordial.Error.«new/2»,
      Erlang.maps.«update/3», Lynx.Term.mapPut, list_pp_nil_2, Erlang.lists.«reverse/1»]
    rw [Elixir.Cordial.Machine.RemoteXPC.«process_frames/3».eq_def]
    simp [Lynx.Term.getMapKeys, Erlang.lists.«reverse/1»])

private theorem step_rst_other_ignored (ph : String) (hph : ph = "awaiting_settings" ∨ ph = "awaiting_reply")
    (ec : Nat) (hec : ec ≤ 0xFFFFFFFF) :
    let wire := Lynx.Term.bitstring (frameWire 4 3 0 5 (pack (integerBits (ec : Int) 32 Bool.false))) 0 (valid_aligned _)
    Elixir.Cordial.Machine.RemoteXPC.«step/2» (litState ph) (.tuple #[.atom "data", wire]) =
      .ok (.tuple #[litState ph, .nil]) := by
  have ⟨_, _, hr5feed, _⟩ := encode_and_feed_rst_stream 5 ec (Or.inr (Or.inr rfl)) hec
  simp only [int_cast_5] at hr5feed
  rcases hph with rfl | rfl <;> (
    unfold Elixir.Cordial.Machine.RemoteXPC.«step/2»
    simp [litState, Lynx.Term.getMapKeys]
    unfold Elixir.Cordial.Machine.RemoteXPC.«feed_h2_chunk/2»
    simp [Lynx.Term.getMapKeys, hr5feed, Erlang.maps.«update/3», Lynx.Term.mapPut]
    rw [Elixir.Cordial.Machine.RemoteXPC.«process_frames/3».eq_def]
    simp [Lynx.Term.getMapKeys]
    unfold Elixir.Cordial.Machine.RemoteXPC.«handle_frame/2»
    simp [frameTerm, Lynx.Term.getMapKeys, list_pp_nil_0, Erlang.lists.«reverse/1»]
    rw [Elixir.Cordial.Machine.RemoteXPC.«process_frames/3».eq_def]
    simp [Lynx.Term.getMapKeys, Erlang.lists.«reverse/1»])

private theorem goaway_rst_case (ph : String) (hph : ph = "awaiting_settings" ∨ ph = "awaiting_reply")
    (sid lsid ec : Nat) (hsid : sid = 1 ∨ sid = 3) (hlsid : lsid ≤ 0x7FFFFFFF) (hec : ec ≤ 0xFFFFFFFF) :
    Elixir.Cordial.RemoteXPCLawsTest.«goaway_and_rst_stream_fail_and_close:ensures/4»
      (.atom ph) (.integer sid) (.integer lsid) (.integer ec) = .ok Lynx.Term.true := by
  have ⟨hgf, hge, _, _⟩ := encode_and_feed_goaway lsid ec hlsid hec
  have ⟨hrf, hre, _, _⟩ := encode_and_feed_rst_stream sid ec (by rcases hsid with rfl | rfl <;> simp) hec
  have ⟨hr5f, hr5e, _, _⟩ := encode_and_feed_rst_stream 5 ec (Or.inr (Or.inr rfl)) hec
  have hsg := step_goaway_closes ph hph lsid ec hlsid hec
  have hsr := step_rst_control_closes ph hph sid ec hsid hec
  have hsr5 := step_rst_other_ignored ph hph ec hec
  have heq := exact_eq_closed_tuple
  unfold Elixir.Cordial.RemoteXPCLawsTest.«goaway_and_rst_stream_fail_and_close:ensures/4»
  simp only [litState, sortedClosedState, sortedState, int_cast_5] at hsg hsr hsr5 heq hr5f hr5e
  simp [hgf, hge, hrf, hre, hr5f, hr5e, hsg, hsr, hsr5,
    Elixir.Cordial.Error.«new/2», heq, Erlang.erlang.«=:=/2_self»]

theorem goaway_and_rst_stream_fail_and_close (phase sid last_stream_id error_code : Lynx.Term)
    (requires :
      Elixir.Cordial.RemoteXPCLawsTest.«goaway_and_rst_stream_fail_and_close:requires/4»
        phase sid last_stream_id error_code = .ok Lynx.Term.true) :
    Elixir.Cordial.RemoteXPCLawsTest.«goaway_and_rst_stream_fail_and_close:ensures/4»
      phase sid last_stream_id error_code = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.RemoteXPCLawsTest.«goaway_and_rst_stream_fail_and_close:requires/4»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨hp, hsid⟩, hls_int⟩, hls_0⟩, hls_max⟩, hec_int⟩, hec_0⟩, hec_max⟩
  cases last_stream_id <;> simp [Erlang.erlang.«is_integer/1»] at hls_int
  rename_i lsi
  cases error_code <;> simp [Erlang.erlang.«is_integer/1»] at hec_int
  rename_i eci
  simp at hls_0 hls_max hec_0 hec_max
  obtain ⟨lsid, rfl⟩ := Int.eq_ofNat_of_zero_le hls_0
  obtain ⟨ec, rfl⟩ := Int.eq_ofNat_of_zero_le hec_0
  have hp_cases : phase = .atom "awaiting_settings" ∨ phase = .atom "awaiting_reply" :=
    Classical.or_iff_not_imp_left.mpr (by simpa using hp)
  have hsid_cases : sid = .integer 1 ∨ sid = .integer 3 :=
    Classical.or_iff_not_imp_left.mpr (by simpa using hsid)
  rcases hp_cases with rfl | rfl <;> rcases hsid_cases with rfl | rfl
  · exact goaway_rst_case "awaiting_settings" (Or.inl rfl) 1 lsid ec (Or.inl rfl) (by omega) (by omega)
  · exact goaway_rst_case "awaiting_settings" (Or.inl rfl) 3 lsid ec (Or.inr rfl) (by omega) (by omega)
  · exact goaway_rst_case "awaiting_reply" (Or.inr rfl) 1 lsid ec (Or.inl rfl) (by omega) (by omega)
  · exact goaway_rst_case "awaiting_reply" (Or.inr rfl) 3 lsid ec (Or.inr rfl) (by omega) (by omega)

/-! ### Proof 6 & 7: Closed, transport error, and timeout behavior -/

theorem closed_and_transport_error_terminal_invariants (phase reason chunk : Lynx.Term)
    (requires :
      Elixir.Cordial.RemoteXPCLawsTest.«closed_and_transport_error_terminal_invariants:requires/3»
        phase reason chunk = .ok Lynx.Term.true) :
    Elixir.Cordial.RemoteXPCLawsTest.«closed_and_transport_error_terminal_invariants:ensures/3»
      phase reason chunk = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.RemoteXPCLawsTest.«closed_and_transport_error_terminal_invariants:requires/3»] at requires
  rcases requires with ⟨hp, hbin⟩
  have hp_cases : phase = .atom "awaiting_settings" ∨ phase = .atom "awaiting_reply" :=
    Classical.or_iff_not_imp_left.mpr (by simpa using hp)
  cases chunk <;> simp [Erlang.erlang.«is_binary/1»] at hbin
  rename_i cbytes ctrail cvalid
  have hct0 : ctrail = 0 := by
    rcases ctrail with ⟨tr, htr⟩
    cases tr with | zero => rfl | succ _ => simp at hbin
  subst hct0
  have heq := exact_eq_closed_tuple
  simp only [litState, sortedClosedState, sortedState] at heq
  rcases hp_cases with rfl | rfl <;> (
    unfold Elixir.Cordial.RemoteXPCLawsTest.«closed_and_transport_error_terminal_invariants:ensures/3»
    simp [Elixir.Cordial.Machine.RemoteXPC.«step/2»,
      Elixir.Cordial.Machine.RemoteXPC.«fail_and_close/2»,
      Elixir.Cordial.Machine.RemoteXPC.«closed/1»,
      Elixir.Cordial.Error.«new/1», Elixir.Cordial.Error.«new/2»,
      Erlang.maps.«update/3», Lynx.Term.getMapKeys, Lynx.Term.mapPut,
      heq, Erlang.erlang.«=:=/2_self»])

theorem timeout_behavior_across_phases (phase : Lynx.Term)
    (requires :
      Elixir.Cordial.RemoteXPCLawsTest.«timeout_behavior_across_phases:requires/1»
        phase = .ok Lynx.Term.true) :
    Elixir.Cordial.RemoteXPCLawsTest.«timeout_behavior_across_phases:ensures/1»
      phase = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.RemoteXPCLawsTest.«timeout_behavior_across_phases:requires/1»] at requires
  have hp_cases : phase = .atom "awaiting_settings" ∨ phase = .atom "awaiting_reply" :=
    Classical.or_iff_not_imp_left.mpr (by simpa using requires)
  have heq := exact_eq_closed_tuple
  simp only [litState, sortedClosedState, sortedState] at heq
  rcases hp_cases with rfl | rfl <;> (
    unfold Elixir.Cordial.RemoteXPCLawsTest.«timeout_behavior_across_phases:ensures/1»
    simp [Elixir.Cordial.Machine.RemoteXPC.«new/0»,
      Elixir.Cordial.Machine.RemoteXPC.«new/1»,
      Elixir.Cordial.Machine.RemoteXPC.«step/2»,
      Elixir.Cordial.Machine.RemoteXPC.«fail_and_close/2»,
      Elixir.Cordial.Machine.RemoteXPC.«closed/1»,
      Elixir.Cordial.Error.«new/1», Elixir.Cordial.Error.«new/2»,
      Erlang.maps.«update/3», Lynx.Term.getMapKeys, Lynx.Term.mapPut,
      heq, Erlang.erlang.«=:=/2_self»])

/-! ### Proof 8: PING acknowledgement preserves phase -/

private theorem encode_and_feed_ping (fl : Nat) (hfl : fl = 0 ∨ fl = 1)
    (pbytes : ByteArray) (hlen : pbytes.size = 8) :
    let frame := frameTerm "ping" fl 0 (.bitstring pbytes 0 (valid_aligned _))
    let wire := Lynx.Term.bitstring (frameWire 8 6 fl 0 pbytes) 0 (valid_aligned _)
    Elixir.Cordial.Wire.HTTP2.«encode_frame/1» frame = .ok (.tuple #[.atom "ok", wire]) ∧
    Elixir.Cordial.Wire.HTTP2.«feed/3» (.bitstring ⟨#[]⟩ 0 (valid_aligned _)) wire (.integer 16777216) =
      .ok (.tuple #[.atom "ok", .cons frame .nil, .bitstring ⟨#[]⟩ 0 (valid_aligned _)]) := by
  have hvlen : Elixir.Cordial.Wire.HTTP2.«validate_header_length/3» (.atom "ping") (.integer fl) (.integer pbytes.size) = .ok (.atom "ok") := by
    rw [hlen]; rcases hfl with rfl | rfl
    · exact validate_header_length_ping0
    · exact validate_header_length_ping1
  have hvpay : Elixir.Cordial.Wire.HTTP2.«validate_payload/3» (.atom "ping") (.integer fl) (.bitstring pbytes 0 (valid_aligned _)) = .ok (.atom "ok") := by
    rcases hfl with rfl | rfl
    · exact validate_payload_ping0 _
    · exact validate_payload_ping1 _
  have henc := encode_frame_ok "ping" 6 fl 0 pbytes
    (by rcases hfl with rfl | rfl <;> decide) (by decide) (by omega) rfl rfl hvlen hvpay
  have hfeed := feed_single_frame_ok "ping" 6 fl 0 pbytes
    (by decide) (by rcases hfl with rfl | rfl <;> decide) (by decide) (by omega) rfl rfl hvlen hvpay
  simp only [hlen, int_cast_8, int_cast_6, int_cast_0] at henc hfeed
  exact ⟨henc, hfeed⟩

theorem ping_acknowledgement_preserves_phase (phase ping_data : Lynx.Term)
    (requires :
      Elixir.Cordial.RemoteXPCLawsTest.«ping_acknowledgement_preserves_phase:requires/2»
        phase ping_data = .ok Lynx.Term.true) :
    Elixir.Cordial.RemoteXPCLawsTest.«ping_acknowledgement_preserves_phase:ensures/2»
      phase ping_data = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.RemoteXPCLawsTest.«ping_acknowledgement_preserves_phase:requires/2»] at requires
  rcases requires with ⟨⟨hp, hbin⟩, hsz⟩
  have hp_cases : phase = .atom "awaiting_settings" ∨ phase = .atom "awaiting_reply" :=
    Classical.or_iff_not_imp_left.mpr (by simpa using hp)
  cases ping_data <;> simp [Erlang.erlang.«is_binary/1»] at hbin
  rename_i pbytes ptrail pvalid
  have hpt0 : ptrail = 0 := by
    rcases ptrail with ⟨tr, htr⟩
    cases tr with | zero => rfl | succ _ => simp at hbin
  subst hpt0
  simp at hsz
  have hlen : pbytes.size = 8 := by omega
  have ⟨henc0, hfeed0⟩ := encode_and_feed_ping 0 (Or.inl rfl) pbytes hlen
  have ⟨henc1, hfeed1⟩ := encode_and_feed_ping 1 (Or.inr rfl) pbytes hlen
  simp only [int_cast_0, int_cast_1] at henc0 hfeed0 henc1 hfeed1
  have hpf0 : Elixir.Cordial.Wire.HTTP2.«ping_frame/1» (.bitstring pbytes 0 (valid_aligned _)) =
      .ok (frameTerm "ping" 0 0 (.bitstring pbytes 0 (valid_aligned _))) := by
    unfold Elixir.Cordial.Wire.HTTP2.«ping_frame/1»
    simp [hlen, frameTerm]
  have hpf1 : Elixir.Cordial.Wire.HTTP2.«ping_ack_frame/1» (.bitstring pbytes 0 (valid_aligned _)) =
      .ok (frameTerm "ping" 1 0 (.bitstring pbytes 0 (valid_aligned _))) := by
    unfold Elixir.Cordial.Wire.HTTP2.«ping_ack_frame/1»
    simp [hlen, frameTerm]
  have henc1' := henc1
  simp only [frameTerm] at henc1'
  have hstep_ping : ∀ ph, ph = "awaiting_settings" ∨ ph = "awaiting_reply" →
      Elixir.Cordial.Machine.RemoteXPC.«step/2» (litState ph)
        (.tuple #[.atom "data", .bitstring (frameWire 8 6 0 0 pbytes) 0 (valid_aligned _)]) =
        .ok (.tuple #[litState ph,
          .cons (.tuple #[.atom "send", .bitstring (frameWire 8 6 1 0 pbytes) 0 (valid_aligned _)]) .nil]) := by
    intro ph hph
    rcases hph with rfl | rfl <;> (
      unfold Elixir.Cordial.Machine.RemoteXPC.«step/2»
      simp [litState, Lynx.Term.getMapKeys]
      unfold Elixir.Cordial.Machine.RemoteXPC.«feed_h2_chunk/2»
      simp [Lynx.Term.getMapKeys, hfeed0, Erlang.maps.«update/3», Lynx.Term.mapPut]
      rw [Elixir.Cordial.Machine.RemoteXPC.«process_frames/3».eq_def]
      simp [Lynx.Term.getMapKeys]
      unfold Elixir.Cordial.Machine.RemoteXPC.«handle_frame/2»
      simp [frameTerm, Lynx.Term.getMapKeys, hlen, Elixir.Cordial.Wire.HTTP2.«ack?/1»,
        Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_0_1, Lynx.Except.tryWith,
        Erlang.erlang.«/=/2», hpf1, henc1', list_pp_nil_1, Erlang.lists.«reverse/1»]
      rw [Elixir.Cordial.Machine.RemoteXPC.«process_frames/3».eq_def]
      simp [Lynx.Term.getMapKeys, Erlang.lists.«reverse/1»])
  have hstep_ack : ∀ ph, ph = "awaiting_settings" ∨ ph = "awaiting_reply" →
      Elixir.Cordial.Machine.RemoteXPC.«step/2» (litState ph)
        (.tuple #[.atom "data", .bitstring (frameWire 8 6 1 0 pbytes) 0 (valid_aligned _)]) =
        .ok (.tuple #[litState ph, .nil]) := by
    intro ph hph
    rcases hph with rfl | rfl <;> (
      unfold Elixir.Cordial.Machine.RemoteXPC.«step/2»
      simp [litState, Lynx.Term.getMapKeys]
      unfold Elixir.Cordial.Machine.RemoteXPC.«feed_h2_chunk/2»
      simp [Lynx.Term.getMapKeys, hfeed1, Erlang.maps.«update/3», Lynx.Term.mapPut]
      rw [Elixir.Cordial.Machine.RemoteXPC.«process_frames/3».eq_def]
      simp [Lynx.Term.getMapKeys]
      unfold Elixir.Cordial.Machine.RemoteXPC.«handle_frame/2»
      simp [frameTerm, Lynx.Term.getMapKeys, Elixir.Cordial.Wire.HTTP2.«ack?/1»,
        Elixir.Cordial.Wire.HTTP2.«flag_set?/2», band_1_1, Lynx.Except.tryWith,
        Erlang.erlang.«/=/2», list_pp_nil_0, Erlang.lists.«reverse/1»]
      rw [Elixir.Cordial.Machine.RemoteXPC.«process_frames/3».eq_def]
      simp [Lynx.Term.getMapKeys, Erlang.lists.«reverse/1»])
  have hv : Lynx.Term.bitstring pbytes 0 pvalid = Lynx.Term.bitstring pbytes 0 (valid_aligned _) := rfl
  rcases hp_cases with rfl | rfl
  · have h1 := hstep_ping "awaiting_settings" (Or.inl rfl)
    have h2 := hstep_ack "awaiting_settings" (Or.inl rfl)
    unfold Elixir.Cordial.RemoteXPCLawsTest.«ping_acknowledgement_preserves_phase:ensures/2»
    simp only [litState] at h1 h2
    simp [hv, hpf0, hpf1, henc0, henc1, h1, h2, Erlang.erlang.«=:=/2_self»]
  · have h1 := hstep_ping "awaiting_reply" (Or.inr rfl)
    have h2 := hstep_ack "awaiting_reply" (Or.inr rfl)
    unfold Elixir.Cordial.RemoteXPCLawsTest.«ping_acknowledgement_preserves_phase:ensures/2»
    simp only [litState] at h1 h2
    simp [hv, hpf0, hpf1, henc0, henc1, h1, h2, Erlang.erlang.«=:=/2_self»]

end RemoteXPCProofs
