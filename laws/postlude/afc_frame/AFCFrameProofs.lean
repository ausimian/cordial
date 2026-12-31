module

public import Lynx
public import Elixir.Cordial.Error
public import Elixir.Cordial.Wire.AFCFrame
public import Elixir.Cordial.WireLawsTest

@[expose] public section

namespace AFCFrameProofs

private def magicBytes : List UInt8 :=
  [67, 70, 65, 54, 76, 80, 65, 65]

private def bin (bs : List UInt8) : Lynx.Term :=
  .bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)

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
  have hlt : 7 - j < 8 := by omega
  simp only [BitVec.getMsbD, BitVec.getLsbD, show 8 - 1 - j = 7 - j by omega,
    hj, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  have hval : (UInt8.ofNat x).toBitVec.toNat = x := ui8_ofNat_toNat x hx
  rw [hval]

private theorem integerBits_little_64_eq_toBits (n : Nat) :
    Lynx.Term.Bitstring.integerBits (n : Int) 64 Bool.true =
      Lynx.Term.Bitstring.toBits ⟨(u64Bytes n).toArray⟩ 0 := by
  apply List.ext_getElem
  · rw [Lynx.Term.Bitstring.integerBits_length, Lynx.Term.Bitstring.toBits_length_aligned]
    rfl
  · intro i h1 h2
    simp only [Lynx.Term.Bitstring.integerBits_length] at h1
    simp only [Lynx.Term.Bitstring.integerBits, Lynx.Term.Bitstring.toBits,
      List.getElem_map, List.getElem_range, ↓reduceIte]
    have hidx : i / 8 < (ByteArray.mk (u64Bytes n).toArray).size := by
      change i / 8 < 8; omega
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

private theorem integerSegment_u64_little (n : Nat) :
    Lynx.Term.Bitstring.integerSegment (.integer n) (.integer 64) 1 Bool.true =
      .ok (bin (u64Bytes n)) := by
  simp only [Lynx.Term.Bitstring.integerSegment]
  change Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (n : Int) 64 Bool.true)) = _
  rw [integerBits_little_64_eq_toBits, Lynx.Term.Bitstring.ofBits_toBits_aligned]
  rfl

private theorem integerSegment_magic :
    Lynx.Term.Bitstring.integerSegment (.integer 4847633750375285057) (.integer 64) 1 Bool.false =
      .ok (bin magicBytes) := rfl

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

private theorem matchEnd_empty :
    Lynx.Term.Bitstring.matchEnd (bin []) = Bool.true := by
  decide

private theorem bin_empty_eq_nil (bs : List UInt8) (v : Lynx.Term.Bitstring.Valid ⟨bs.toArray⟩ 0)
    (h : Erlang.erlang.«=:=/2» (.bitstring ⟨bs.toArray⟩ 0 v)
      (.bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = .ok (.atom "true")) :
    bs = [] := by
  simp [Erlang.erlang.«=:=/2», Lynx.Term.binary_compareExact_eq] at h
  exact h

theorem afc_frame_raw_roundtrip (operation packet_num header_payload data_payload : Lynx.Term)
    (requires :
      Elixir.Cordial.WireLawsTest.«afc_frame_raw_roundtrip:requires/4»
        operation packet_num header_payload data_payload = .ok Lynx.Term.true) :
    Elixir.Cordial.WireLawsTest.«afc_frame_raw_roundtrip:ensures/4»
        operation packet_num header_payload data_payload = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.WireLawsTest.«afc_frame_raw_roundtrip:requires/4»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hop, hop0⟩, hopmax⟩, hpkt⟩, hpkt0⟩, hpktmax⟩, hhbin⟩, hdbin⟩, hlen⟩, hdata⟩
  cases operation <;> simp [Erlang.erlang.«is_integer/1»] at hop
  rename_i op
  cases packet_num <;> simp [Erlang.erlang.«is_integer/1»] at hpkt
  rename_i pkt
  cases header_payload <;> simp [Erlang.erlang.«is_binary/1»] at hhbin
  rename_i hbytes htrail hvalid
  have hhtr0 : htrail = 0 := by
    rcases htrail with ⟨tr, htr⟩
    cases tr with
    | zero => rfl
    | succ _ => simp at hhbin
  subst hhtr0
  cases data_payload <;> simp [Erlang.erlang.«is_binary/1»] at hdbin
  rename_i dbytes dtrail dvalid
  have hdtr0 : dtrail = 0 := by
    rcases dtrail with ⟨tr, htr⟩
    cases tr with
    | zero => rfl
    | succ _ => simp at hdbin
  subst hdtr0
  simp at hop0 hopmax hpkt0 hpktmax
  simp [Erlang.erlang.«byte_size/1»] at hlen
  obtain ⟨opn, rfl⟩ := Int.eq_ofNat_of_zero_le hop0
  obtain ⟨pktn, rfl⟩ := Int.eq_ofNat_of_zero_le hpkt0
  rcases hbytes with ⟨⟨hbs⟩⟩
  rcases dbytes with ⟨⟨dbs⟩⟩
  have hop_lt : opn < 2 ^ 64 := by omega
  have hpkt_lt : pktn < 2 ^ 64 := by omega
  have hlen_bs : 40 + hbs.length + dbs.length ≤ 16777216 := by
    simp [ByteArray.size] at hlen; omega
  let this_len := 40 + hbs.length
  let entire_len := this_len + dbs.length
  have hthis_lt : this_len < 2 ^ 64 := by omega
  have hentire_lt : entire_len < 2 ^ 64 := by omega
  let hdr3 : List UInt8 := u64Bytes opn
  let hdr2 : List UInt8 := u64Bytes pktn ++ hdr3
  let hdr1 : List UInt8 := u64Bytes this_len ++ hdr2
  let hdr0 : List UInt8 := u64Bytes entire_len ++ hdr1
  let hdr : List UInt8 := magicBytes ++ hdr0
  let body : List UInt8 := hbs ++ dbs
  let full : List UInt8 := hdr ++ body
  have hhdr_len : hdr.length = 40 := by
    simp [hdr, magicBytes, hdr0, hdr1, hdr2, hdr3, u64Bytes]
  have hbody_len : body.length = hbs.length + dbs.length := by simp [body]
  have hfull_len : full.length = entire_len := by
    simp [full, hhdr_len, hbody_len, entire_len, this_len]; omega
  have hnot_op2_hdr : ¬ (opn = 2 ∧ hbs.length ≠ 0) := by
    intro ⟨heq, hne⟩
    rcases hdata with hne2 | ⟨_, hemp⟩
    · simp [Erlang.erlang.«=/=/2», heq] at hne2
    · have hnil := bin_empty_eq_nil hbs hvalid hemp
      exact hne (by simp [hnil])
  have hthis_eq : (40 : Int) + (hbs.length : Int) = (this_len : Int) := by omega
  have hentire_eq : (this_len : Int) + (dbs.length : Int) = (entire_len : Int) := by omega
  have hnot_big : ¬ (16777216 : Int) < (entire_len : Int) := by omega
  have hnot_u64 : ¬ (18446744073709551615 : Int) < (entire_len : Int) := by omega
  have hnot_small_this : ¬ (this_len : Int) < 40 := by omega
  have hnot_small_entire : ¬ (entire_len : Int) < (this_len : Int) := by omega
  have hfull_eq :
      magicBytes ++ (u64Bytes entire_len ++ (u64Bytes this_len ++ (u64Bytes pktn ++ (u64Bytes opn ++ (hbs ++ dbs))))) = full := by
    simp [full, hdr, body, hdr0, hdr1, hdr2, hdr3, List.append_assoc]
  have henc :
      Elixir.Cordial.Wire.AFCFrame.«encode_raw/4»
        (.integer opn) (.integer pktn) (bin hbs) (bin dbs) =
      .ok (.tuple #[.atom "ok", bin full]) := by
    simp [Elixir.Cordial.Wire.AFCFrame.«encode_raw/4»,
      Elixir.Cordial.Wire.AFCFrame.«encode_raw/5»,
      integerSegment_magic, integerSegment_u64_little, binarySegment_bin, append_bin,
      Except.bind,
      hop0, hopmax, hpkt0, hpktmax, hthis_eq, hentire_eq, hnot_big, hnot_u64, hfull_eq]
  have hmb_hdr : Lynx.Term.Bitstring.matchBinary (bin full) (.integer 40) 8 =
      some (bin hdr, bin body) := by
    have h := matchBinary_prefix full 40 (by omega)
    have htake : full.take 40 = hdr := by
      simp [full, List.take_append_of_le_length (show 40 ≤ hdr.length by omega),
        List.take_of_length_le (show hdr.length ≤ 40 by omega)]
    have hdrop : full.drop 40 = body := by simp [full, hhdr_len]
    rw [htake, hdrop] at h; exact h
  have hmb_magic : Lynx.Term.Bitstring.matchBinary (bin hdr) (.integer 8) 8 =
      some (bin magicBytes, bin hdr0) := by
    have h := matchBinary_prefix hdr 8 (by omega)
    have hmlen : magicBytes.length = 8 := rfl
    have htake : hdr.take 8 = magicBytes := by
      simp [hdr, List.take_append_of_le_length (show 8 ≤ magicBytes.length by omega),
        List.take_of_length_le (show magicBytes.length ≤ 8 by omega)]
    have hdrop : hdr.drop 8 = hdr0 := by simp [hdr, hmlen]
    rw [htake, hdrop] at h; exact h
  have hmi0 : Lynx.Term.Bitstring.matchInteger (bin hdr0) (.integer 64) 1 Bool.false Bool.true =
      some (.integer entire_len, bin hdr1) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes (u64Bytes entire_len) hdr1
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by simp [u64Bytes])
    rw [u64Bytes_foldr entire_len hentire_lt] at h; exact h
  have hmi1 : Lynx.Term.Bitstring.matchInteger (bin hdr1) (.integer 64) 1 Bool.false Bool.true =
      some (.integer this_len, bin hdr2) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes (u64Bytes this_len) hdr2
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by simp [u64Bytes])
    rw [u64Bytes_foldr this_len hthis_lt] at h; exact h
  have hmi2 : Lynx.Term.Bitstring.matchInteger (bin hdr2) (.integer 64) 1 Bool.false Bool.true =
      some (.integer pktn, bin hdr3) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes (u64Bytes pktn) hdr3
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by simp [u64Bytes])
    rw [u64Bytes_foldr pktn hpkt_lt] at h; exact h
  have hmi3 : Lynx.Term.Bitstring.matchInteger (bin hdr3) (.integer 64) 1 Bool.false Bool.true =
      some (.integer opn, bin []) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes (u64Bytes opn) []
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by simp [u64Bytes])
    rw [u64Bytes_foldr opn hop_lt, List.append_nil] at h; exact h
  have hmagic_ne :
      Erlang.erlang.«/=/2» (bin magicBytes)
        (.bitstring ⟨#[67, 70, 65, 54, 76, 80, 65, 65]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
      .ok (.atom "false") := rfl
  have hdec_hdr :
      Elixir.Cordial.Wire.AFCFrame.«decode_header/2» (bin hdr) (.integer 16777216) =
      .ok (.tuple #[.atom "ok", .map [
        (.atom "entire_length", .integer entire_len),
        (.atom "this_length", .integer this_len),
        (.atom "packet_num", .integer pktn),
        (.atom "operation", .integer opn)]]) := by
    by_cases h2 : (opn : Int) = 2
    · have h0 : hbs.length = 0 := Classical.byContradiction fun h => hnot_op2_hdr ⟨by omega, h⟩
      have ht40 : (this_len : Int) = 40 := by omega
      have he40 : ¬ (entire_len : Int) < 40 := by omega
      simp [Elixir.Cordial.Wire.AFCFrame.«decode_header/2»,
        Elixir.Cordial.Wire.AFCFrame.«validate_header/6»,
        hhdr_len, hmb_magic, hmi0, hmi1, hmi2, hmi3, matchEnd_empty, Lynx.Term.Bitstring.extract,
        hmagic_ne, hnot_big, h2, ht40, he40]
    · simp [Elixir.Cordial.Wire.AFCFrame.«decode_header/2»,
        Elixir.Cordial.Wire.AFCFrame.«validate_header/6»,
        hhdr_len, hmb_magic, hmi0, hmi1, hmi2, hmi3, matchEnd_empty, Lynx.Term.Bitstring.extract,
        hmagic_ne, hnot_small_this, hnot_small_entire, hnot_big, h2]
  have hmb_body : Lynx.Term.Bitstring.matchBinary (bin body) (.integer hbs.length) 8 =
      some (bin hbs, bin dbs) := by
    have h := matchBinary_prefix body hbs.length (by simp [body])
    have htake : body.take hbs.length = hbs := by
      simp [body, List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
    have hdrop : body.drop hbs.length = dbs := by simp [body]
    rw [htake, hdrop] at h; exact h
  have hmt_dbs := matchTail_size dbs
  let frame : Lynx.Term :=
    .map [(.atom "__struct__", .atom "Elixir.Cordial.Wire.AFCFrame"),
      (.atom "operation", .integer opn),
      (.atom "packet_num", .integer pktn),
      (.atom "header_payload", bin hbs),
      (.atom "data_payload", bin dbs)]
  have hdec_body :
      Elixir.Cordial.Wire.AFCFrame.«decode_body/2»
        (.map [(.atom "entire_length", .integer entire_len),
               (.atom "this_length", .integer this_len),
               (.atom "packet_num", .integer pktn),
               (.atom "operation", .integer opn)])
        (bin body) =
      .ok (.tuple #[.atom "ok", frame]) := by
    have hsub_body : (entire_len : Int) - 40 = (body.length : Int) := by omega
    have hsub_h : (this_len : Int) - 40 = (hbs.length : Int) := by omega
    have hsub_d : (entire_len : Int) - (this_len : Int) = (dbs.length : Int) := by omega
    have hge40 : (40 : Int) ≤ (this_len : Int) := by omega
    have hge_et : (this_len : Int) ≤ (entire_len : Int) := by omega
    by_cases h2 : (opn : Int) = 2
    · have h0 : hbs.length = 0 := Classical.byContradiction fun h => hnot_op2_hdr ⟨by omega, h⟩
      have ht40 : (this_len : Int) = 40 := by omega
      have he40 : (40 : Int) ≤ (entire_len : Int) := by omega
      have hsub_h0 : (0 : Int) = (hbs.length : Int) := by omega
      have hbd : (body.length : Int) = (dbs.length : Int) := by omega
      simp [Elixir.Cordial.Wire.AFCFrame.«decode_body/2»,
        Lynx.Term.getMapKeys, he40, hsub_body, hsub_h0, hbd, h2, ht40,
        hmb_body, hmt_dbs, Lynx.Term.Bitstring.extract, frame]
    · simp [Elixir.Cordial.Wire.AFCFrame.«decode_body/2»,
        Lynx.Term.getMapKeys, hge40, hge_et, hsub_body, hsub_h, hsub_d, h2,
        hmb_body, hmt_dbs, Lynx.Term.Bitstring.extract, frame]
  have hdec :
      Elixir.Cordial.Wire.AFCFrame.«decode_raw/1» (bin full) =
      .ok (.tuple #[.atom "ok", frame]) := by
    have hnot_lt40 : ¬ (full.length : Int) < 40 := by omega
    have hsub_body : (entire_len : Int) - 40 = (body.length : Int) := by omega
    have hmb_b_all : Lynx.Term.Bitstring.matchBinary (bin body) (.integer body.length) 8 =
        some (bin body, bin []) := by
      have h := matchBinary_prefix body body.length (Nat.le_refl _)
      simp at h; exact h
    have hmt_body := matchTail_aligned body
    have hmt_nil := matchTail_aligned []
    simp [Elixir.Cordial.Wire.AFCFrame.«decode_raw/1»,
      Elixir.Cordial.Wire.AFCFrame.«decode_raw/2»,
      Elixir.Cordial.Wire.AFCFrame.«take_raw/2»,
      hnot_lt40, hmb_hdr, hmt_body, Lynx.Term.Bitstring.extract,
      hdec_hdr, Lynx.Term.getMapKeys, hsub_body, hmb_b_all, hmt_nil, hdec_body]
    rfl
  simp [Elixir.Cordial.WireLawsTest.«afc_frame_raw_roundtrip:ensures/4»,
    show (Lynx.Term.bitstring ⟨hbs.toArray⟩ 0 hvalid) = bin hbs from rfl,
    show (Lynx.Term.bitstring ⟨dbs.toArray⟩ 0 dvalid) = bin dbs from rfl,
    henc, hdec, frame, Erlang.erlang.«=:=/2_self»]

theorem afc_frame_rejects_oversized
    (operation packet_num header_payload data_payload max_frame_size : Lynx.Term)
    (requires :
      Elixir.Cordial.WireLawsTest.«afc_frame_rejects_oversized:requires/5»
        operation packet_num header_payload data_payload max_frame_size = .ok Lynx.Term.true) :
    Elixir.Cordial.WireLawsTest.«afc_frame_rejects_oversized:ensures/5»
        operation packet_num header_payload data_payload max_frame_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.WireLawsTest.«afc_frame_rejects_oversized:requires/5»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hop, hop0⟩, hopmax⟩, hpkt⟩, hpkt0⟩, hpktmax⟩, hhbin⟩, hdbin⟩, hmax⟩, hmax40⟩, hoversize⟩
  cases operation <;> simp [Erlang.erlang.«is_integer/1»] at hop
  rename_i op
  cases packet_num <;> simp [Erlang.erlang.«is_integer/1»] at hpkt
  rename_i pkt
  cases header_payload <;> simp [Erlang.erlang.«is_binary/1»] at hhbin
  rename_i hbytes htrail hvalid
  have hhtr0 : htrail = 0 := by
    rcases htrail with ⟨tr, htr⟩
    cases tr with
    | zero => rfl
    | succ _ => simp at hhbin
  subst hhtr0
  cases data_payload <;> simp [Erlang.erlang.«is_binary/1»] at hdbin
  rename_i dbytes dtrail dvalid
  have hdtr0 : dtrail = 0 := by
    rcases dtrail with ⟨tr, htr⟩
    cases tr with
    | zero => rfl
    | succ _ => simp at hdbin
  subst hdtr0
  cases max_frame_size <;> simp [Erlang.erlang.«is_integer/1»] at hmax
  rename_i maxSz
  simp at hop0 hopmax hpkt0 hpktmax hmax40
  simp [Erlang.erlang.«byte_size/1»] at hoversize
  have hgt : maxSz < 40 + (hbytes.size : Int) + (dbytes.size : Int) := by omega
  simp [Elixir.Cordial.WireLawsTest.«afc_frame_rejects_oversized:ensures/5»,
    Elixir.Cordial.Wire.AFCFrame.«encode_raw/5»,
    Elixir.Cordial.Error.«new/2»,
    Erlang.erlang.«is_integer/1», Erlang.erlang.«is_binary/1», Erlang.erlang.«byte_size/1»,
    hop0, hopmax, hpkt0, hpktmax, hmax40, hgt]

theorem afc_frame_rejects_bad_magic (magic rest max_frame_size : Lynx.Term)
    (requires :
      Elixir.Cordial.WireLawsTest.«afc_frame_rejects_bad_magic:requires/3»
        magic rest max_frame_size = .ok Lynx.Term.true) :
    Elixir.Cordial.WireLawsTest.«afc_frame_rejects_bad_magic:ensures/3»
        magic rest max_frame_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.WireLawsTest.«afc_frame_rejects_bad_magic:requires/3»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨hmbin, hmlen⟩, hmne⟩, hrbin⟩, hrlen⟩, hmax⟩, hmax40⟩
  cases magic <;> simp [Erlang.erlang.«is_binary/1»] at hmbin
  rename_i mbytes mtrail mvalid
  have hmtr0 : mtrail = 0 := by
    rcases mtrail with ⟨tr, htr⟩
    cases tr with
    | zero => rfl
    | succ _ => simp at hmbin
  subst hmtr0
  cases rest <;> simp [Erlang.erlang.«is_binary/1»] at hrbin
  rename_i rbytes rtrail rvalid
  have hrtr0 : rtrail = 0 := by
    rcases rtrail with ⟨tr, htr⟩
    cases tr with
    | zero => rfl
    | succ _ => simp at hrbin
  subst hrtr0
  cases max_frame_size <;> simp [Erlang.erlang.«is_integer/1»] at hmax
  rename_i maxSz
  simp at hmax40
  simp [Erlang.erlang.«byte_size/1»] at hmlen hrlen
  rcases mbytes with ⟨⟨mbs⟩⟩
  rcases rbytes with ⟨⟨rbs⟩⟩
  have hmbs_len : mbs.length = 8 := by simp [ByteArray.size] at hmlen; omega
  have hrbs_len : rbs.length = 32 := by simp [ByteArray.size] at hrlen; omega
  let hdr := mbs ++ rbs
  have hhdr_len : hdr.length = 40 := by simp [hdr, hmbs_len, hrbs_len]
  let r0 := rbs.take 8
  let s1 := rbs.drop 8
  let r1 := s1.take 8
  let s2 := s1.drop 8
  let r2 := s2.take 8
  let s3 := s2.drop 8
  have hr0_len : r0.length = 8 := by simp [r0, hrbs_len]
  have hs1_len : s1.length = 24 := by simp [s1, hrbs_len]
  have hr1_len : r1.length = 8 := by simp [r1, hs1_len]
  have hs2_len : s2.length = 16 := by simp [s2, hs1_len]
  have hr2_len : r2.length = 8 := by simp [r2, hs2_len]
  have hs3_len : s3.length = 8 := by simp [s3, hs2_len]
  have eq0 : r0 ++ s1 = rbs := List.take_append_drop 8 rbs
  have eq1 : r1 ++ s2 = s1 := List.take_append_drop 8 s1
  have eq2 : r2 ++ s3 = s2 := List.take_append_drop 8 s2
  have hmb_m : Lynx.Term.Bitstring.matchBinary (bin hdr) (.integer 8) 8 =
      some (bin mbs, bin rbs) := by
    have h := matchBinary_prefix hdr 8 (by omega)
    have htake : hdr.take 8 = mbs := by
      simp [hdr, List.take_append_of_le_length (show 8 ≤ mbs.length by omega),
        List.take_of_length_le (show mbs.length ≤ 8 by omega)]
    have hdrop : hdr.drop 8 = rbs := by simp [hdr, hmbs_len]
    rw [htake, hdrop] at h; exact h
  let v0 : Nat := r0.foldr (fun byte value => byte.toNat + 256 * value) 0
  let v1 : Nat := r1.foldr (fun byte value => byte.toNat + 256 * value) 0
  let v2 : Nat := r2.foldr (fun byte value => byte.toNat + 256 * value) 0
  let v3 : Nat := s3.foldr (fun byte value => byte.toNat + 256 * value) 0
  have hmi0 : Lynx.Term.Bitstring.matchInteger (bin rbs) (.integer 64) 1 Bool.false Bool.true =
      some (.integer v0, bin s1) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes r0 s1
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by omega)
    simpa only [bin, eq0] using h
  have hmi1 : Lynx.Term.Bitstring.matchInteger (bin s1) (.integer 64) 1 Bool.false Bool.true =
      some (.integer v1, bin s2) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes r1 s2
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by omega)
    simpa only [bin, eq1] using h
  have hmi2 : Lynx.Term.Bitstring.matchInteger (bin s2) (.integer 64) 1 Bool.false Bool.true =
      some (.integer v2, bin s3) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes r2 s3
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by omega)
    simpa only [bin, eq2] using h
  have hmi3 : Lynx.Term.Bitstring.matchInteger (bin s3) (.integer 64) 1 Bool.false Bool.true =
      some (.integer v3, bin []) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes s3 []
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by omega)
    simpa only [bin, List.append_nil] using h
  have hmagic_ne :
      Erlang.erlang.«/=/2» (bin mbs)
        (.bitstring ⟨#[67, 70, 65, 54, 76, 80, 65, 65]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
      .ok (.atom "true") := by
    simp [bin, Erlang.erlang.«/=/2», Lynx.Term.binary_compare_eq]
    simp [Erlang.erlang.«=/=/2», Lynx.Term.binary_compareExact_eq] at hmne
    exact hmne
  simp [Elixir.Cordial.WireLawsTest.«afc_frame_rejects_bad_magic:ensures/3»,
    show (Lynx.Term.bitstring ⟨mbs.toArray⟩ 0 mvalid) = bin mbs from rfl,
    show (Lynx.Term.bitstring ⟨rbs.toArray⟩ 0 rvalid) = bin rbs from rfl,
    binarySegment_bin, append_bin, Except.bind,
    Elixir.Cordial.Wire.AFCFrame.«decode_header/2»,
    Elixir.Cordial.Wire.AFCFrame.«validate_header/6»,
    Elixir.Cordial.Error.«new/2»,
    show mbs ++ rbs = hdr from rfl,
    hhdr_len, hmax40, hmb_m, hmi0, hmi1, hmi2, hmi3, matchEnd_empty,
    Lynx.Term.Bitstring.extract, hmagic_ne]

theorem afc_frame_rejects_invalid_lengths
    (entire_length this_length packet_num operation max_frame_size : Lynx.Term)
    (requires :
      Elixir.Cordial.WireLawsTest.«afc_frame_rejects_invalid_lengths:requires/5»
        entire_length this_length packet_num operation max_frame_size = .ok Lynx.Term.true) :
    Elixir.Cordial.WireLawsTest.«afc_frame_rejects_invalid_lengths:ensures/5»
        entire_length this_length packet_num operation max_frame_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.WireLawsTest.«afc_frame_rejects_invalid_lengths:requires/5»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨he, he0⟩, hemax⟩, ht⟩, ht0⟩, htmax⟩, hp⟩, hp0⟩, hpmax⟩, ho⟩, ho0⟩, homax⟩, hmax⟩, hmax40⟩, hbad⟩
  cases entire_length <;> simp [Erlang.erlang.«is_integer/1»] at he
  rename_i e
  cases this_length <;> simp [Erlang.erlang.«is_integer/1»] at ht
  rename_i t
  cases packet_num <;> simp [Erlang.erlang.«is_integer/1»] at hp
  rename_i p
  cases operation <;> simp [Erlang.erlang.«is_integer/1»] at ho
  rename_i o
  cases max_frame_size <;> simp [Erlang.erlang.«is_integer/1»] at hmax
  rename_i maxSz
  simp at he0 hemax ht0 htmax hp0 hpmax ho0 homax hmax40
  obtain ⟨en, rfl⟩ := Int.eq_ofNat_of_zero_le he0
  obtain ⟨tn, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨pn, rfl⟩ := Int.eq_ofNat_of_zero_le hp0
  obtain ⟨on_, rfl⟩ := Int.eq_ofNat_of_zero_le ho0
  have he_lt : en < 2 ^ 64 := by omega
  have ht_lt : tn < 2 ^ 64 := by omega
  have hp_lt : pn < 2 ^ 64 := by omega
  have ho_lt : on_ < 2 ^ 64 := by omega
  let hdr3 : List UInt8 := u64Bytes on_
  let hdr2 : List UInt8 := u64Bytes pn ++ hdr3
  let hdr1 : List UInt8 := u64Bytes tn ++ hdr2
  let hdr0 : List UInt8 := u64Bytes en ++ hdr1
  let hdr : List UInt8 := magicBytes ++ hdr0
  have hhdr_len : hdr.length = 40 := by
    simp [hdr, magicBytes, hdr0, hdr1, hdr2, hdr3, u64Bytes]
  have hmb_magic : Lynx.Term.Bitstring.matchBinary (bin hdr) (.integer 8) 8 =
      some (bin magicBytes, bin hdr0) := by
    have h := matchBinary_prefix hdr 8 (by omega)
    have hmlen : magicBytes.length = 8 := rfl
    have htake : hdr.take 8 = magicBytes := by
      simp [hdr, List.take_append_of_le_length (show 8 ≤ magicBytes.length by omega),
        List.take_of_length_le (show magicBytes.length ≤ 8 by omega)]
    have hdrop : hdr.drop 8 = hdr0 := by simp [hdr, hmlen]
    rw [htake, hdrop] at h; exact h
  have hmi0 : Lynx.Term.Bitstring.matchInteger (bin hdr0) (.integer 64) 1 Bool.false Bool.true =
      some (.integer en, bin hdr1) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes (u64Bytes en) hdr1
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by simp [u64Bytes])
    rw [u64Bytes_foldr en he_lt] at h; exact h
  have hmi1 : Lynx.Term.Bitstring.matchInteger (bin hdr1) (.integer 64) 1 Bool.false Bool.true =
      some (.integer tn, bin hdr2) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes (u64Bytes tn) hdr2
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by simp [u64Bytes])
    rw [u64Bytes_foldr tn ht_lt] at h; exact h
  have hmi2 : Lynx.Term.Bitstring.matchInteger (bin hdr2) (.integer 64) 1 Bool.false Bool.true =
      some (.integer pn, bin hdr3) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes (u64Bytes pn) hdr3
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by simp [u64Bytes])
    rw [u64Bytes_foldr pn hp_lt] at h; exact h
  have hmi3 : Lynx.Term.Bitstring.matchInteger (bin hdr3) (.integer 64) 1 Bool.false Bool.true =
      some (.integer on_, bin []) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes (u64Bytes on_) []
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by simp [u64Bytes])
    rw [u64Bytes_foldr on_ ho_lt, List.append_nil] at h; exact h
  have hmagic_ne :
      Erlang.erlang.«/=/2» (bin magicBytes)
        (.bitstring ⟨#[67, 70, 65, 54, 76, 80, 65, 65]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
      .ok (.atom "false") := rfl
  have hhdr_eq : magicBytes ++ (u64Bytes en ++ (u64Bytes tn ++ (u64Bytes pn ++ u64Bytes on_))) = hdr := rfl
  by_cases ht40 : (tn : Int) < 40
  · simp [Elixir.Cordial.WireLawsTest.«afc_frame_rejects_invalid_lengths:ensures/5»,
      integerSegment_magic, integerSegment_u64_little, append_bin, Except.bind, hhdr_eq,
      Elixir.Cordial.Wire.AFCFrame.«decode_header/2»,
      Elixir.Cordial.Wire.AFCFrame.«validate_header/6»,
      Elixir.Cordial.Error.«new/2»,
      hhdr_len, hmax40, hmb_magic, hmi0, hmi1, hmi2, hmi3, matchEnd_empty,
      Lynx.Term.Bitstring.extract, hmagic_ne, ht40]
  · by_cases het : (en : Int) < (tn : Int)
    · simp [Elixir.Cordial.WireLawsTest.«afc_frame_rejects_invalid_lengths:ensures/5»,
        integerSegment_magic, integerSegment_u64_little, append_bin, Except.bind, hhdr_eq,
        Elixir.Cordial.Wire.AFCFrame.«decode_header/2»,
        Elixir.Cordial.Wire.AFCFrame.«validate_header/6»,
        Elixir.Cordial.Error.«new/2»,
        hhdr_len, hmax40, hmb_magic, hmi0, hmi1, hmi2, hmi3, matchEnd_empty,
        Lynx.Term.Bitstring.extract, hmagic_ne, ht40, het]
    · have hbig : maxSz < (en : Int) := by
        simp [Lynx.Except.orElse] at hbad
        omega
      simp [Elixir.Cordial.WireLawsTest.«afc_frame_rejects_invalid_lengths:ensures/5»,
        integerSegment_magic, integerSegment_u64_little, append_bin, Except.bind, hhdr_eq,
        Elixir.Cordial.Wire.AFCFrame.«decode_header/2»,
        Elixir.Cordial.Wire.AFCFrame.«validate_header/6»,
        Elixir.Cordial.Error.«new/2»,
        hhdr_len, hmax40, hmb_magic, hmi0, hmi1, hmi2, hmi3, matchEnd_empty,
        Lynx.Term.Bitstring.extract, hmagic_ne, ht40, het, hbig]

theorem afc_frame_rejects_data_header_payload
    (entire_length this_length packet_num max_frame_size : Lynx.Term)
    (requires :
      Elixir.Cordial.WireLawsTest.«afc_frame_rejects_data_header_payload:requires/4»
        entire_length this_length packet_num max_frame_size = .ok Lynx.Term.true) :
    Elixir.Cordial.WireLawsTest.«afc_frame_rejects_data_header_payload:ensures/4»
        entire_length this_length packet_num max_frame_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.WireLawsTest.«afc_frame_rejects_data_header_payload:requires/4»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨he, he0⟩, hemax⟩, ht⟩, ht40⟩, hte⟩, hp⟩, hp0⟩, hpmax⟩, hmax⟩, hmaxe⟩
  cases entire_length <;> simp [Erlang.erlang.«is_integer/1»] at he
  rename_i e
  cases this_length <;> simp [Erlang.erlang.«is_integer/1»] at ht
  rename_i t
  cases packet_num <;> simp [Erlang.erlang.«is_integer/1»] at hp
  rename_i p
  cases max_frame_size <;> simp [Erlang.erlang.«is_integer/1»] at hmax
  rename_i maxSz
  simp at he0 hemax ht40 hte hp0 hpmax hmaxe
  obtain ⟨en, rfl⟩ := Int.eq_ofNat_of_zero_le he0
  obtain ⟨tn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ t)
  obtain ⟨pn, rfl⟩ := Int.eq_ofNat_of_zero_le hp0
  have he_lt : en < 2 ^ 64 := by omega
  have ht_lt : tn < 2 ^ 64 := by omega
  have hp_lt : pn < 2 ^ 64 := by omega
  have hmax40 : (40 : Int) ≤ maxSz := by omega
  have hnot_t40 : ¬ (tn : Int) < 40 := by omega
  have hnot_et : ¬ (en : Int) < (tn : Int) := by omega
  have hnot_big : ¬ maxSz < (en : Int) := by omega
  have ht_ne40 : ¬ (tn : Int) = 40 := by omega
  let hdr3 : List UInt8 := u64Bytes 2
  let hdr2 : List UInt8 := u64Bytes pn ++ hdr3
  let hdr1 : List UInt8 := u64Bytes tn ++ hdr2
  let hdr0 : List UInt8 := u64Bytes en ++ hdr1
  let hdr : List UInt8 := magicBytes ++ hdr0
  have hhdr_len : hdr.length = 40 := by
    simp [hdr, magicBytes, hdr0, hdr1, hdr2, hdr3, u64Bytes]
  have hmb_magic : Lynx.Term.Bitstring.matchBinary (bin hdr) (.integer 8) 8 =
      some (bin magicBytes, bin hdr0) := by
    have h := matchBinary_prefix hdr 8 (by omega)
    have hmlen : magicBytes.length = 8 := rfl
    have htake : hdr.take 8 = magicBytes := by
      simp [hdr, List.take_append_of_le_length (show 8 ≤ magicBytes.length by omega),
        List.take_of_length_le (show magicBytes.length ≤ 8 by omega)]
    have hdrop : hdr.drop 8 = hdr0 := by simp [hdr, hmlen]
    rw [htake, hdrop] at h; exact h
  have hmi0 : Lynx.Term.Bitstring.matchInteger (bin hdr0) (.integer 64) 1 Bool.false Bool.true =
      some (.integer en, bin hdr1) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes (u64Bytes en) hdr1
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by simp [u64Bytes])
    rw [u64Bytes_foldr en he_lt] at h; exact h
  have hmi1 : Lynx.Term.Bitstring.matchInteger (bin hdr1) (.integer 64) 1 Bool.false Bool.true =
      some (.integer tn, bin hdr2) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes (u64Bytes tn) hdr2
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by simp [u64Bytes])
    rw [u64Bytes_foldr tn ht_lt] at h; exact h
  have hmi2 : Lynx.Term.Bitstring.matchInteger (bin hdr2) (.integer 64) 1 Bool.false Bool.true =
      some (.integer pn, bin hdr3) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes (u64Bytes pn) hdr3
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by simp [u64Bytes])
    rw [u64Bytes_foldr pn hp_lt] at h; exact h
  have hmi3 : Lynx.Term.Bitstring.matchInteger (bin hdr3) (.integer 64) 1 Bool.false Bool.true =
      some (.integer 2, bin []) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes (u64Bytes 2) []
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by simp [u64Bytes])
    rw [u64Bytes_foldr 2 (by decide), List.append_nil] at h; exact h
  have hmagic_ne :
      Erlang.erlang.«/=/2» (bin magicBytes)
        (.bitstring ⟨#[67, 70, 65, 54, 76, 80, 65, 65]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
      .ok (.atom "false") := rfl
  have hseg2 :
      Lynx.Term.Bitstring.integerSegment (.integer 2) (.integer 64) 1 Bool.true =
        .ok (bin (u64Bytes 2)) := integerSegment_u64_little 2
  have hhdr_eq : magicBytes ++ (u64Bytes en ++ (u64Bytes tn ++ (u64Bytes pn ++ u64Bytes 2))) = hdr := rfl
  simp [Elixir.Cordial.WireLawsTest.«afc_frame_rejects_data_header_payload:ensures/4»,
    integerSegment_magic, integerSegment_u64_little, hseg2, append_bin, Except.bind, hhdr_eq,
    Elixir.Cordial.Wire.AFCFrame.«decode_header/2»,
    Elixir.Cordial.Wire.AFCFrame.«validate_header/6»,
    Elixir.Cordial.Error.«new/2»,
    hhdr_len, hmax40, hmb_magic, hmi0, hmi1, hmi2, hmi3, matchEnd_empty,
    Lynx.Term.Bitstring.extract, hmagic_ne, hnot_t40, hnot_et, hnot_big, ht_ne40]

end AFCFrameProofs
