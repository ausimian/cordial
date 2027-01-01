module

public import Lynx
public import Elixir.Cordial.Error
public import Elixir.Cordial.Wire.CDTunnel
public import Elixir.Cordial.CDTunnelIPv6LawsTest

@[expose] public section

namespace CDTunnelProofs

private def magicBytes : List UInt8 :=
  [67, 68, 84, 117, 110, 110, 101, 108]

private def bin (bs : List UInt8) : Lynx.Term :=
  .bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)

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

private theorem integerSegment_u16_big (n : Nat) :
    Lynx.Term.Bitstring.integerSegment (.integer n) (.integer 16) 1 Bool.false =
      .ok (bin (u16Bytes n)) := by
  simp only [Lynx.Term.Bitstring.integerSegment]
  change Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (n : Int) 16 Bool.false)) = _
  rw [integerBits_big_16_eq_toBits, Lynx.Term.Bitstring.ofBits_toBits_aligned]
  rfl

private theorem integerSegment_magic :
    Lynx.Term.Bitstring.integerSegment (.integer 4847091962298131820) (.integer 64) 1 Bool.false =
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

private theorem matchEnd_empty :
    Lynx.Term.Bitstring.matchEnd (bin []) = Bool.true := by
  decide

private theorem binary_part_prefix (bs : List UInt8) (n : Nat) (hle : n ≤ bs.length) :
    Erlang.erlang.«binary_part/3» (bin bs) (.integer 0) (.integer n) = .ok (bin (bs.take n)) := by
  have hnot_neg : ¬ ((n : Int) < 0) := by omega
  have hle' : (n : Int) ≤ (ByteArray.mk bs.toArray).size := by
    simp [ByteArray.size]; omega
  have hextract : (ByteArray.mk bs.toArray).extract 0 n = ByteArray.mk (bs.take n).toArray := by
    apply ByteArray.ext
    apply Array.ext
    · change ((ByteArray.mk bs.toArray).extract 0 n).size = (bs.take n).toArray.size
      rw [ByteArray.size_extract]; simp [ByteArray.size]
    · intro i hi1 hi2
      change ((ByteArray.mk bs.toArray).extract 0 n)[i] = (bs.take n).toArray[i]
      rw [ByteArray.getElem_extract]
      simp [ByteArray.getElem_eq_getElem_data]
  simp only [bin, Erlang.erlang.«binary_part/3», hnot_neg, ↓reduceIte, Int.zero_add,
    Int.le_refl, Int.natCast_nonneg, hle', and_self, Int.toNat_zero, Int.toNat_natCast, hextract]

private theorem encode_raw_ok (pbs : List UInt8) (max : Nat)
    (hle_max : pbs.length ≤ max) (hle_u16 : pbs.length ≤ 65535) :
    Elixir.Cordial.Wire.CDTunnel.«encode_raw/2» (bin pbs) (.integer max) =
      .ok (.tuple #[.atom "ok", bin (magicBytes ++ (u16Bytes pbs.length ++ pbs))]) := by
  have hnb1 : ¬ (max : Int) < (pbs.length : Int) := by omega
  have hnb2 : ¬ (65535 : Int) < (pbs.length : Int) := by omega
  simp [Elixir.Cordial.Wire.CDTunnel.«encode_raw/2»,
    integerSegment_magic, integerSegment_u16_big, binarySegment_bin, append_bin,
    Except.bind, hnb1, hnb2]

private theorem decode_header_encoded (n max : Nat) (hle_max : n ≤ max) (hle_u16 : n ≤ 65535) :
    Elixir.Cordial.Wire.CDTunnel.«decode_header/2» (bin (magicBytes ++ u16Bytes n)) (.integer max) =
      .ok (.tuple #[.atom "ok", .map [(.atom "payload_length", .integer n)]]) := by
  let hdr := magicBytes ++ u16Bytes n
  have hhdr_len : hdr.length = 10 := by simp [hdr, magicBytes, u16Bytes]
  have hmb_m : Lynx.Term.Bitstring.matchBinary (bin hdr) (.integer 8) 8 =
      some (bin magicBytes, bin (u16Bytes n)) := by
    have h := matchBinary_prefix hdr 8 (by omega)
    have htake : hdr.take 8 = magicBytes := by
      simp [hdr, List.take_append_of_le_length (show 8 ≤ magicBytes.length by decide),
        List.take_of_length_le (show magicBytes.length ≤ 8 by decide)]
    have hdrop : hdr.drop 8 = u16Bytes n := by simp [hdr, magicBytes]
    rw [htake, hdrop] at h; exact h
  have hmi : Lynx.Term.Bitstring.matchInteger (bin (u16Bytes n)) (.integer 16) 1 Bool.false Bool.false =
      some (.integer n, bin []) := by
    have h := Lynx.Term.Bitstring.matchInteger_bytes (u16Bytes n) []
      (Lynx.Term.Bitstring.valid_aligned _) 16 (by simp [u16Bytes])
    rw [u16Bytes_foldl n (by omega), List.append_nil] at h; exact h
  have hmagic_ne :
      Erlang.erlang.«/=/2» (bin magicBytes)
        (.bitstring ⟨#[67, 68, 84, 117, 110, 110, 101, 108]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
      .ok (.atom "false") := rfl
  have hnb : ¬ (max : Int) < (n : Int) := by omega
  simp [Elixir.Cordial.Wire.CDTunnel.«decode_header/2»,
    Elixir.Cordial.Wire.CDTunnel.«validate_header/3»,
    show magicBytes ++ u16Bytes n = hdr from rfl,
    hhdr_len, hmb_m, hmi, matchEnd_empty, Lynx.Term.Bitstring.extract, hmagic_ne, hnb]

private theorem decode_body_exact (pbs : List UInt8) (hle_u16 : pbs.length ≤ 65535) :
    Elixir.Cordial.Wire.CDTunnel.«decode_body/2»
        (.map [(.atom "payload_length", .integer pbs.length)]) (bin pbs) =
      .ok (.tuple #[.atom "ok", bin pbs]) := by
  have hle : (pbs.length : Int) ≤ 65535 := by omega
  simp [Elixir.Cordial.Wire.CDTunnel.«decode_body/2», Lynx.Term.getMapKeys, hle]

private theorem take_raw_encoded_trailing (pbs tbs : List UInt8) (max : Nat)
    (hle_max : pbs.length ≤ max) (hle_u16 : pbs.length ≤ 65535) :
    Elixir.Cordial.Wire.CDTunnel.«take_raw/2»
        (bin ((magicBytes ++ (u16Bytes pbs.length ++ pbs)) ++ tbs)) (.integer max) =
      .ok (.tuple #[.atom "ok", bin pbs, bin tbs]) := by
  let hdr := magicBytes ++ u16Bytes pbs.length
  let rest := pbs ++ tbs
  let full := (magicBytes ++ (u16Bytes pbs.length ++ pbs)) ++ tbs
  have hhdr_len : hdr.length = 10 := by simp [hdr, magicBytes, u16Bytes]
  have hfull_eq : full = hdr ++ rest := by simp [full, hdr, rest, List.append_assoc]
  have hfull_len : full.length = 10 + pbs.length + tbs.length := by
    rw [hfull_eq]; simp [hhdr_len, rest]; omega
  have hnot_lt10 : ¬ ((10 : Int) + (pbs.length : Int) + (tbs.length : Int) < 10) := by omega
  have hmb_hdr : Lynx.Term.Bitstring.matchBinary (bin full) (.integer 10) 8 =
      some (bin hdr, bin rest) := by
    have h := matchBinary_prefix full 10 (by omega)
    have htake : full.take 10 = hdr := by
      rw [hfull_eq]
      simp [List.take_append_of_le_length (show 10 ≤ hdr.length by omega),
        List.take_of_length_le (show hdr.length ≤ 10 by omega)]
    have hdrop : full.drop 10 = rest := by rw [hfull_eq]; simp [hhdr_len]
    rw [htake, hdrop] at h; exact h
  have hmt_rest := matchTail_aligned rest
  have hdec_hdr :
      Elixir.Cordial.Wire.CDTunnel.«decode_header/2» (bin hdr) (.integer max) =
        .ok (.tuple #[.atom "ok", .map [(.atom "payload_length", .integer pbs.length)]]) :=
    decode_header_encoded pbs.length max hle_max hle_u16
  have hkeys :
      Lynx.Term.getMapKeys [.atom "payload_length"]
        (.map [(.atom "payload_length", .integer pbs.length)]) = [.integer pbs.length] := by
    simp [Lynx.Term.getMapKeys]
  have hnot_short : ¬ ((pbs.length : Int) + (tbs.length : Int) < (pbs.length : Int)) := by omega
  have hmb_body : Lynx.Term.Bitstring.matchBinary (bin rest) (.integer pbs.length) 8 =
      some (bin pbs, bin tbs) := by
    have h := matchBinary_prefix rest pbs.length (by simp [rest])
    have htake : rest.take pbs.length = pbs := by
      simp [rest, List.take_append_of_le_length (Nat.le_refl _),
        List.take_of_length_le (Nat.le_refl _)]
    have hdrop : rest.drop pbs.length = tbs := by simp [rest]
    rw [htake, hdrop] at h; exact h
  have hmt_tbs := matchTail_aligned tbs
  have hdec_body := decode_body_exact pbs hle_u16
  change Elixir.Cordial.Wire.CDTunnel.«take_raw/2» (bin full) (.integer max) = _
  simp only [Elixir.Cordial.Wire.CDTunnel.«take_raw/2»,
    Elixir.Cordial.Wire.CDTunnel.«take_complete_header/2»,
    Elixir.Cordial.Wire.CDTunnel.«take_body/3»,
    is_binary_bin, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2_integers»,
    Int.natCast_nonneg, ↓reduceIte, Lynx.Except.guard, Lynx.Except.andAlso,
    Lynx.Except.tryWith, Lynx.Term.true, Lynx.Term.false, byte_size_bin, hfull_len,
    Erlang.erlang.«</2_integers», List.length_append, Int.natCast_add,
    show ((10 : Nat) : Int) = 10 from rfl,
    hnot_lt10, hmb_hdr, hmt_rest, Lynx.Term.Bitstring.extract,
    hdec_hdr, hkeys, rest,
    hnot_short, hmb_body, hmt_tbs, hdec_body, bind, Except.bind, pure, Except.pure]

theorem cd_tunnel_raw_roundtrip (payload max_frame_size : Lynx.Term)
    (requires :
      Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_raw_roundtrip:requires/2»
        payload max_frame_size = .ok Lynx.Term.true) :
    Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_raw_roundtrip:ensures/2»
        payload max_frame_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_raw_roundtrip:requires/2»] at requires
  rcases requires with ⟨⟨⟨⟨hpbin, hmaxint⟩, hmax0⟩, hle_max⟩, hle_u16⟩
  cases payload <;> simp [Erlang.erlang.«is_binary/1»] at hpbin
  rename_i pbytes ptrail pvalid
  have hptr0 : ptrail = 0 := by
    rcases ptrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hpbin
  subst hptr0
  cases max_frame_size <;> simp [Erlang.erlang.«is_integer/1»] at hmaxint
  rename_i m
  simp at hmax0
  obtain ⟨mn, rfl⟩ := Int.eq_ofNat_of_zero_le hmax0
  rcases pbytes with ⟨⟨pbs⟩⟩
  simp [Erlang.erlang.«byte_size/1», ByteArray.size] at hle_max hle_u16
  have hle_max' : pbs.length ≤ mn := by omega
  have hle_u16' : pbs.length ≤ 65535 := by omega
  have henc := encode_raw_ok pbs mn hle_max' hle_u16'
  have htake := take_raw_encoded_trailing pbs [] mn hle_max' hle_u16'
  rw [List.append_nil] at htake
  have hdec :
      Elixir.Cordial.Wire.CDTunnel.«decode_raw/2»
        (bin (magicBytes ++ (u16Bytes pbs.length ++ pbs))) (.integer mn) =
      .ok (.tuple #[.atom "ok", bin pbs]) := by
    simp [Elixir.Cordial.Wire.CDTunnel.«decode_raw/2», htake]
    rfl
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_raw_roundtrip:ensures/2»,
    show (Lynx.Term.bitstring ⟨pbs.toArray⟩ 0 pvalid) = bin pbs from rfl,
    henc, hdec, Erlang.erlang.«=:=/2_self»]

theorem cd_tunnel_header_body_roundtrip (payload max_frame_size : Lynx.Term)
    (requires :
      Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_header_body_roundtrip:requires/2»
        payload max_frame_size = .ok Lynx.Term.true) :
    Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_header_body_roundtrip:ensures/2»
        payload max_frame_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_header_body_roundtrip:requires/2»] at requires
  rcases requires with ⟨⟨⟨⟨hpbin, hmaxint⟩, hmax0⟩, hle_max⟩, hle_u16⟩
  cases payload <;> simp [Erlang.erlang.«is_binary/1»] at hpbin
  rename_i pbytes ptrail pvalid
  have hptr0 : ptrail = 0 := by
    rcases ptrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hpbin
  subst hptr0
  cases max_frame_size <;> simp [Erlang.erlang.«is_integer/1»] at hmaxint
  rename_i m
  simp at hmax0
  obtain ⟨mn, rfl⟩ := Int.eq_ofNat_of_zero_le hmax0
  rcases pbytes with ⟨⟨pbs⟩⟩
  simp [Erlang.erlang.«byte_size/1», ByteArray.size] at hle_max hle_u16
  have hle_max' : pbs.length ≤ mn := by omega
  have hle_u16' : pbs.length ≤ 65535 := by omega
  have henc := encode_raw_ok pbs mn hle_max' hle_u16'
  let hdr := magicBytes ++ u16Bytes pbs.length
  let full := magicBytes ++ (u16Bytes pbs.length ++ pbs)
  have hfull_eq : full = hdr ++ pbs := by simp [full, hdr, List.append_assoc]
  have hhdr_len : hdr.length = 10 := by simp [hdr, magicBytes, u16Bytes]
  have hmb : Lynx.Term.Bitstring.matchBinary (bin full) (.integer 10) 8 =
      some (bin hdr, bin pbs) := by
    have h := matchBinary_prefix full 10 (by rw [hfull_eq]; simp [hhdr_len])
    have htake : full.take 10 = hdr := by
      rw [hfull_eq]
      simp [List.take_append_of_le_length (show 10 ≤ hdr.length by omega),
        List.take_of_length_le (show hdr.length ≤ 10 by omega)]
    have hdrop : full.drop 10 = pbs := by rw [hfull_eq]; simp [hhdr_len]
    rw [htake, hdrop] at h; exact h
  have hmt := matchTail_aligned pbs
  have hdec_hdr :
      Elixir.Cordial.Wire.CDTunnel.«decode_header/2» (bin hdr) (.integer mn) =
        .ok (.tuple #[.atom "ok", .map [(.atom "payload_length", .integer pbs.length)]]) :=
    decode_header_encoded pbs.length mn hle_max' hle_u16'
  have hdec_body := decode_body_exact pbs hle_u16'
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_header_body_roundtrip:ensures/2»,
    show (Lynx.Term.bitstring ⟨pbs.toArray⟩ 0 pvalid) = bin pbs from rfl,
    henc, show magicBytes ++ (u16Bytes pbs.length ++ pbs) = full from rfl,
    hmb, hmt, Lynx.Term.Bitstring.extract, hdec_hdr, hdec_body, Erlang.erlang.«=:=/2_self»]

theorem cd_tunnel_preserves_trailing (payload trailing max_frame_size : Lynx.Term)
    (requires :
      Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_preserves_trailing:requires/3»
        payload trailing max_frame_size = .ok Lynx.Term.true) :
    Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_preserves_trailing:ensures/3»
        payload trailing max_frame_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_preserves_trailing:requires/3»] at requires
  rcases requires with ⟨⟨⟨⟨⟨hpbin, htbin⟩, hmaxint⟩, hmax0⟩, hle_max⟩, hle_u16⟩
  cases payload <;> simp [Erlang.erlang.«is_binary/1»] at hpbin
  rename_i pbytes ptrail pvalid
  have hptr0 : ptrail = 0 := by
    rcases ptrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hpbin
  subst hptr0
  cases trailing <;> simp [Erlang.erlang.«is_binary/1»] at htbin
  rename_i tbytes ttrail tvalid
  have httr0 : ttrail = 0 := by
    rcases ttrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at htbin
  subst httr0
  cases max_frame_size <;> simp [Erlang.erlang.«is_integer/1»] at hmaxint
  rename_i m
  simp at hmax0
  obtain ⟨mn, rfl⟩ := Int.eq_ofNat_of_zero_le hmax0
  rcases pbytes with ⟨⟨pbs⟩⟩
  rcases tbytes with ⟨⟨tbs⟩⟩
  simp [Erlang.erlang.«byte_size/1», ByteArray.size] at hle_max hle_u16
  have hle_max' : pbs.length ≤ mn := by omega
  have hle_u16' : pbs.length ≤ 65535 := by omega
  have henc := encode_raw_ok pbs mn hle_max' hle_u16'
  have htake := take_raw_encoded_trailing pbs tbs mn hle_max' hle_u16'
  simp only [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_preserves_trailing:ensures/3»,
    show (Lynx.Term.bitstring ⟨pbs.toArray⟩ 0 pvalid) = bin pbs from rfl,
    show (Lynx.Term.bitstring ⟨tbs.toArray⟩ 0 tvalid) = bin tbs from rfl,
    henc, binarySegment_bin, append_bin, bind, Except.bind,
    htake, Erlang.erlang.«=:=/2_self»]

theorem cd_tunnel_rejects_oversized (payload max_frame_size : Lynx.Term)
    (requires :
      Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_rejects_oversized:requires/2»
        payload max_frame_size = .ok Lynx.Term.true) :
    Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_rejects_oversized:ensures/2»
        payload max_frame_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_rejects_oversized:requires/2»] at requires
  rcases requires with ⟨⟨⟨hpbin, hmaxint⟩, hmax0⟩, hoversize⟩
  cases payload <;> simp [Erlang.erlang.«is_binary/1»] at hpbin
  rename_i pbytes ptrail pvalid
  have hptr0 : ptrail = 0 := by
    rcases ptrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hpbin
  subst hptr0
  cases max_frame_size <;> simp [Erlang.erlang.«is_integer/1»] at hmaxint
  rename_i m
  simp at hmax0
  simp [Erlang.erlang.«byte_size/1»] at hoversize
  by_cases hgt_max : m < (pbytes.size : Int)
  · simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_rejects_oversized:ensures/2»,
      Elixir.Cordial.Wire.CDTunnel.«encode_raw/2», Elixir.Cordial.Error.«new/2»,
      Erlang.erlang.«is_binary/1», Erlang.erlang.«is_integer/1», Erlang.erlang.«byte_size/1»,
      hmax0, hgt_max]
  · have hgt_u16 : (65535 : Int) < (pbytes.size : Int) := hoversize (by omega)
    simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_rejects_oversized:ensures/2»,
      Elixir.Cordial.Wire.CDTunnel.«encode_raw/2», Elixir.Cordial.Error.«new/2»,
      Erlang.erlang.«is_binary/1», Erlang.erlang.«is_integer/1», Erlang.erlang.«byte_size/1»,
      hmax0, hgt_max, hgt_u16]

theorem cd_tunnel_rejects_bad_magic (magic length max_frame_size : Lynx.Term)
    (requires :
      Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_rejects_bad_magic:requires/3»
        magic length max_frame_size = .ok Lynx.Term.true) :
    Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_rejects_bad_magic:ensures/3»
        magic length max_frame_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_rejects_bad_magic:requires/3»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨hmbin, hmlen⟩, hmne⟩, hlint⟩, hl0⟩, hlmax⟩, hmaxint⟩, hmax0⟩
  cases magic <;> simp [Erlang.erlang.«is_binary/1»] at hmbin
  rename_i mbytes mtrail mvalid
  have hmtr0 : mtrail = 0 := by
    rcases mtrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hmbin
  subst hmtr0
  cases length <;> simp [Erlang.erlang.«is_integer/1»] at hlint
  rename_i len
  cases max_frame_size <;> simp [Erlang.erlang.«is_integer/1»] at hmaxint
  rename_i m
  simp at hl0 hlmax hmax0
  obtain ⟨ln, rfl⟩ := Int.eq_ofNat_of_zero_le hl0
  rcases mbytes with ⟨⟨mbs⟩⟩
  simp [Erlang.erlang.«byte_size/1», ByteArray.size] at hmlen
  have hmbs_len : mbs.length = 8 := by omega
  let hdr := mbs ++ u16Bytes ln
  have hhdr_len : hdr.length = 10 := by simp [hdr, hmbs_len, u16Bytes]
  have hmb : Lynx.Term.Bitstring.matchBinary (bin hdr) (.integer 8) 8 =
      some (bin mbs, bin (u16Bytes ln)) := by
    have h := matchBinary_prefix hdr 8 (by omega)
    have htake : hdr.take 8 = mbs := by
      simp [hdr, List.take_append_of_le_length (show 8 ≤ mbs.length by omega),
        List.take_of_length_le (show mbs.length ≤ 8 by omega)]
    have hdrop : hdr.drop 8 = u16Bytes ln := by simp [hdr, hmbs_len]
    rw [htake, hdrop] at h; exact h
  have hmi : Lynx.Term.Bitstring.matchInteger (bin (u16Bytes ln)) (.integer 16) 1 Bool.false Bool.false =
      some (.integer ln, bin []) := by
    have h := Lynx.Term.Bitstring.matchInteger_bytes (u16Bytes ln) []
      (Lynx.Term.Bitstring.valid_aligned _) 16 (by simp [u16Bytes])
    rw [u16Bytes_foldl ln (by omega), List.append_nil] at h; exact h
  have hmagic_ne :
      Erlang.erlang.«/=/2» (bin mbs)
        (.bitstring ⟨#[67, 68, 84, 117, 110, 110, 101, 108]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
      .ok (.atom "true") := by
    simp [bin, Erlang.erlang.«/=/2», Lynx.Term.binary_compare_eq]
    simp [Erlang.erlang.«=/=/2», Lynx.Term.binary_compareExact_eq] at hmne
    exact hmne
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_rejects_bad_magic:ensures/3»,
    show (Lynx.Term.bitstring ⟨mbs.toArray⟩ 0 mvalid) = bin mbs from rfl,
    binarySegment_bin, integerSegment_u16_big, append_bin, Except.bind,
    Elixir.Cordial.Wire.CDTunnel.«decode_header/2»,
    Elixir.Cordial.Wire.CDTunnel.«validate_header/3»,
    Elixir.Cordial.Error.«new/2»,
    show mbs ++ u16Bytes ln = hdr from rfl,
    hmax0, hhdr_len, hmb, hmi, matchEnd_empty, Lynx.Term.Bitstring.extract, hmagic_ne]

/-! ## `CDTunnel.take_raw` specification, fragmentation, and retained-buffer bound -/

private abbrev errObj (detail : Lynx.Term) : Lynx.Term :=
  .map [(.atom "__struct__", .atom "Elixir.Cordial.Error"),
    (.atom "__exception__", .atom "true"),
    (.atom "reason", .atom "invalid_frame"),
    (.atom "detail", detail)]

private def errTerm (detail : Lynx.Term) : Lynx.Term :=
  .tuple #[.atom "error", errObj detail]

private theorem u16_foldl_lt (bs : List UInt8) (hlen : bs.length = 2) :
    bs.foldl (fun value byte => value * 256 + byte.toNat) 0 < 65536 := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | rest⟩⟩ <;> simp at hlen
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  simp [List.foldl]
  omega

private theorem take_raw_spec (bs : List UInt8) (max : Nat) :
    (∃ (payload rest : List UInt8),
      Elixir.Cordial.Wire.CDTunnel.«take_raw/2» (bin bs) (.integer max) =
        .ok (.tuple #[.atom "ok", bin payload, bin rest]) ∧
      ∀ tail : List UInt8,
        Elixir.Cordial.Wire.CDTunnel.«take_raw/2» (bin (bs ++ tail)) (.integer max) =
          .ok (.tuple #[.atom "ok", bin payload, bin (rest ++ tail)])) ∨
    (bs.length < 10 + max ∧ bs.length < 10 + 65535 ∧
      Elixir.Cordial.Wire.CDTunnel.«take_raw/2» (bin bs) (.integer max) =
        .ok (.tuple #[.atom "more", bin bs])) ∨
    (∃ detail : Lynx.Term,
      Elixir.Cordial.Wire.CDTunnel.«take_raw/2» (bin bs) (.integer max) = .ok (errTerm detail) ∧
      ∀ tail : List UInt8,
        Elixir.Cordial.Wire.CDTunnel.«take_raw/2» (bin (bs ++ tail)) (.integer max) =
          .ok (errTerm detail)) := by
  have hmax0 : (0 : Int) ≤ (max : Int) := by omega
  by_cases hlt10 : bs.length < 10
  · let p : Nat := if bs.length < 8 then bs.length else 8
    have hp_le_bs : p ≤ bs.length := by dsimp [p]; split <;> omega
    have hp_le_m : p ≤ magicBytes.length := by
      have : magicBytes.length = 8 := rfl
      dsimp [p]; split <;> omega
    have hbp_bs := binary_part_prefix bs p hp_le_bs
    have hbp_m := binary_part_prefix magicBytes p hp_le_m
    have hlt10' : (bs.length : Int) < 10 := by omega
    by_cases hpref : bs.take p = magicBytes.take p
    · right; left
      have heq_bp : Erlang.erlang.«==/2» (bin (bs.take p)) (bin (magicBytes.take p)) =
          .ok (.atom "true") := by
        rw [hpref]; simp [bin, Erlang.erlang.«==/2»]
      refine ⟨by omega, by omega, ?_⟩
      by_cases h8 : bs.length < 8
      · have h8' : (bs.length : Int) < 8 := by omega
        have hp_eq : p = bs.length := by simp [p, h8]
        rw [hp_eq, List.take_length] at hbp_bs heq_bp
        rw [hp_eq] at hbp_m
        simp [Elixir.Cordial.Wire.CDTunnel.«take_raw/2»,
          Elixir.Cordial.Wire.CDTunnel.«check_partial_magic/1»,
          hmax0, hlt10', h8', hbp_bs,
          show (Lynx.Term.bitstring ⟨#[67, 68, 84, 117, 110, 110, 101, 108]⟩ 0
            (Lynx.Term.Bitstring.valid_aligned _)) = bin magicBytes from rfl,
          hbp_m, heq_bp]
      · have h8' : ¬ (bs.length : Int) < 8 := by omega
        have hp_eq : p = 8 := by simp [p, h8]
        have hbp_bs8 : Erlang.erlang.«binary_part/3» (bin bs) (.integer 0) (.integer 8) =
            .ok (bin (bs.take 8)) := by simpa [hp_eq] using hbp_bs
        have hbp_m8 : Erlang.erlang.«binary_part/3» (bin magicBytes) (.integer 0) (.integer 8) =
            .ok (bin (magicBytes.take 8)) := by simpa [hp_eq] using hbp_m
        rw [hp_eq] at heq_bp
        simp [Elixir.Cordial.Wire.CDTunnel.«take_raw/2»,
          Elixir.Cordial.Wire.CDTunnel.«check_partial_magic/1»,
          hmax0, hlt10', h8', hbp_bs8,
          show (Lynx.Term.bitstring ⟨#[67, 68, 84, 117, 110, 110, 101, 108]⟩ 0
            (Lynx.Term.Bitstring.valid_aligned _)) = bin magicBytes from rfl,
          hbp_m8, heq_bp]
    · right; right
      have hne_bp : Erlang.erlang.«==/2» (bin (bs.take p)) (bin (magicBytes.take p)) =
          .ok (.atom "false") := by
        have hba : (ByteArray.mk (bs.take p).toArray) ≠ (ByteArray.mk (magicBytes.take p).toArray) := by
          intro heq
          apply hpref
          have := congrArg (fun b : ByteArray => b.data.toList) heq
          simpa using this
        simp [bin, Erlang.erlang.«==/2», Lynx.Term.binary_compare_eq, hba]
      refine ⟨.atom "bad_cdtunnel_magic", ?_, ?_⟩
      · by_cases h8 : bs.length < 8
        · have h8' : (bs.length : Int) < 8 := by omega
          have hp_eq : p = bs.length := by simp [p, h8]
          rw [hp_eq, List.take_length] at hbp_bs hne_bp
          rw [hp_eq] at hbp_m
          simp [Elixir.Cordial.Wire.CDTunnel.«take_raw/2»,
            Elixir.Cordial.Wire.CDTunnel.«check_partial_magic/1»,
            Elixir.Cordial.Error.«new/2», errTerm,
            hmax0, hlt10', h8', hbp_bs,
            show (Lynx.Term.bitstring ⟨#[67, 68, 84, 117, 110, 110, 101, 108]⟩ 0
              (Lynx.Term.Bitstring.valid_aligned _)) = bin magicBytes from rfl,
            hbp_m, hne_bp]
        · have h8' : ¬ (bs.length : Int) < 8 := by omega
          have hp_eq : p = 8 := by simp [p, h8]
          have hbp_bs8 : Erlang.erlang.«binary_part/3» (bin bs) (.integer 0) (.integer 8) =
              .ok (bin (bs.take 8)) := by simpa [hp_eq] using hbp_bs
          have hbp_m8 : Erlang.erlang.«binary_part/3» (bin magicBytes) (.integer 0) (.integer 8) =
              .ok (bin (magicBytes.take 8)) := by simpa [hp_eq] using hbp_m
          rw [hp_eq] at hne_bp
          simp [Elixir.Cordial.Wire.CDTunnel.«take_raw/2»,
            Elixir.Cordial.Wire.CDTunnel.«check_partial_magic/1»,
            Elixir.Cordial.Error.«new/2», errTerm,
            hmax0, hlt10', h8', hbp_bs8,
            show (Lynx.Term.bitstring ⟨#[67, 68, 84, 117, 110, 110, 101, 108]⟩ 0
              (Lynx.Term.Bitstring.valid_aligned _)) = bin magicBytes from rfl,
            hbp_m8, hne_bp]
      · intro tail
        let bs' := bs ++ tail
        have htake_p : bs'.take p = bs.take p := List.take_append_of_le_length hp_le_bs
        by_cases hlt10_t : bs'.length < 10
        · let p' : Nat := if bs'.length < 8 then bs'.length else 8
          have hp_le_p' : p ≤ p' := by
            dsimp [p, p', bs']; split <;> split <;> simp at * <;> omega
          have hp'_le_bs' : p' ≤ bs'.length := by dsimp [p']; split <;> omega
          have hp'_le_m : p' ≤ magicBytes.length := by
            have : magicBytes.length = 8 := rfl
            dsimp [p']; split <;> omega
          have hpref' : bs'.take p' ≠ magicBytes.take p' := by
            intro heq
            apply hpref
            have h1 := congrArg (List.take p) heq
            rw [List.take_take, List.take_take, Nat.min_eq_left hp_le_p', htake_p] at h1
            exact h1
          have hbp_bs' := binary_part_prefix bs' p' hp'_le_bs'
          have hbp_m' := binary_part_prefix magicBytes p' hp'_le_m
          have hne_bp' : Erlang.erlang.«==/2» (bin (bs'.take p')) (bin (magicBytes.take p')) =
              .ok (.atom "false") := by
            have hba : (ByteArray.mk (bs'.take p').toArray) ≠ (ByteArray.mk (magicBytes.take p').toArray) := by
              intro heq
              apply hpref'
              have := congrArg (fun b : ByteArray => b.data.toList) heq
              simpa using this
            simp [bin, Erlang.erlang.«==/2», Lynx.Term.binary_compare_eq, hba]
          have hlt10_t' : (bs'.length : Int) < 10 := by omega
          change Elixir.Cordial.Wire.CDTunnel.«take_raw/2» (bin bs') (.integer max) = _
          by_cases h8' : bs'.length < 8
          · have h8'' : (bs'.length : Int) < 8 := by omega
            have hp'_eq : p' = bs'.length := by simp [p', h8']
            rw [hp'_eq, List.take_length] at hbp_bs' hne_bp'
            rw [hp'_eq] at hbp_m'
            simp [Elixir.Cordial.Wire.CDTunnel.«take_raw/2»,
              Elixir.Cordial.Wire.CDTunnel.«check_partial_magic/1»,
              Elixir.Cordial.Error.«new/2», errTerm,
              hmax0, hlt10_t', h8'', hbp_bs',
              show (Lynx.Term.bitstring ⟨#[67, 68, 84, 117, 110, 110, 101, 108]⟩ 0
                (Lynx.Term.Bitstring.valid_aligned _)) = bin magicBytes from rfl,
              hbp_m', hne_bp']
          · have h8'' : ¬ (bs'.length : Int) < 8 := by omega
            have hp'_eq : p' = 8 := by simp [p', h8']
            have hbp_bs8' : Erlang.erlang.«binary_part/3» (bin bs') (.integer 0) (.integer 8) =
                .ok (bin (bs'.take 8)) := by simpa [hp'_eq] using hbp_bs'
            have hbp_m8' : Erlang.erlang.«binary_part/3» (bin magicBytes) (.integer 0) (.integer 8) =
                .ok (bin (magicBytes.take 8)) := by simpa [hp'_eq] using hbp_m'
            rw [hp'_eq] at hne_bp'
            simp [Elixir.Cordial.Wire.CDTunnel.«take_raw/2»,
              Elixir.Cordial.Wire.CDTunnel.«check_partial_magic/1»,
              Elixir.Cordial.Error.«new/2», errTerm,
              hmax0, hlt10_t', h8'', hbp_bs8',
              show (Lynx.Term.bitstring ⟨#[67, 68, 84, 117, 110, 110, 101, 108]⟩ 0
                (Lynx.Term.Bitstring.valid_aligned _)) = bin magicBytes from rfl,
              hbp_m8', hne_bp']
        · have hnot10_t : ¬ (bs'.length : Int) < 10 := by omega
          let hdr := bs'.take 10
          let r := bs'.drop 10
          have hhdr_len : hdr.length = 10 := by simp [hdr]; omega
          let m := hdr.take 8
          let lbytes := hdr.drop 8
          have hl_len : lbytes.length = 2 := by simp [lbytes, hhdr_len]
          let sz : Nat := lbytes.foldl (fun v b => v * 256 + b.toNat) 0
          have hm_ne : m ≠ magicBytes := by
            intro heq
            apply hpref
            have h1 := congrArg (List.take p) heq
            have hp8 : p ≤ 8 := by dsimp [p]; split <;> omega
            have hm_eq : m.take p = bs'.take p := by
              simp only [m, hdr, List.take_take]
              have : min p (min 8 10) = p := by omega
              rw [this]
            rw [hm_eq, htake_p] at h1
            exact h1
          have hmb_hdr : Lynx.Term.Bitstring.matchBinary (bin bs') (.integer 10) 8 =
              some (bin hdr, bin r) := matchBinary_prefix bs' 10 (by omega)
          have hmt_r := matchTail_aligned r
          have hmb_m : Lynx.Term.Bitstring.matchBinary (bin hdr) (.integer 8) 8 =
              some (bin m, bin lbytes) := matchBinary_prefix hdr 8 (by omega)
          have hmi : Lynx.Term.Bitstring.matchInteger (bin lbytes) (.integer 16) 1 Bool.false Bool.false =
              some (.integer sz, bin []) := by
            have h := Lynx.Term.Bitstring.matchInteger_bytes lbytes []
              (Lynx.Term.Bitstring.valid_aligned _) 16 (by omega)
            rw [List.append_nil] at h; exact h
          have hmagic_ne :
              Erlang.erlang.«/=/2» (bin m)
                (.bitstring ⟨#[67, 68, 84, 117, 110, 110, 101, 108]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
              .ok (.atom "true") := by
            have hba : (ByteArray.mk m.toArray) ≠ (ByteArray.mk #[67, 68, 84, 117, 110, 110, 101, 108]) := by
              intro heq
              apply hm_ne
              have := congrArg (fun b : ByteArray => b.data.toList) heq
              simpa [magicBytes] using this
            simp [bin, Erlang.erlang.«/=/2», Lynx.Term.binary_compare_eq, hba]
          have hdec_err :
              Elixir.Cordial.Wire.CDTunnel.«decode_header/2» (bin hdr) (.integer max) =
                .ok (errTerm (.atom "bad_cdtunnel_magic")) := by
            simp [Elixir.Cordial.Wire.CDTunnel.«decode_header/2»,
              Elixir.Cordial.Wire.CDTunnel.«validate_header/3»,
              Elixir.Cordial.Error.«new/2», errTerm,
              hmax0, hhdr_len, hmb_m, hmi, matchEnd_empty, Lynx.Term.Bitstring.extract, hmagic_ne]
          change Elixir.Cordial.Wire.CDTunnel.«take_raw/2» (bin bs') (.integer max) = _
          simp [Elixir.Cordial.Wire.CDTunnel.«take_raw/2»,
            Elixir.Cordial.Wire.CDTunnel.«take_complete_header/2»,
            hmax0, hnot10_t, hmb_hdr, hmt_r, Lynx.Term.Bitstring.extract, hdec_err, errTerm]
  · let hdr := bs.take 10
    let r := bs.drop 10
    have hhdr_len : hdr.length = 10 := by simp [hdr]; omega
    have hr_len : r.length + 10 = bs.length := by simp [r]; omega
    let m := hdr.take 8
    let lbytes := hdr.drop 8
    have hl_len : lbytes.length = 2 := by simp [lbytes, hhdr_len]
    let sz : Nat := lbytes.foldl (fun v b => v * 256 + b.toNat) 0
    have hsz_lt : sz < 65536 := u16_foldl_lt lbytes hl_len
    have hmb_hdr : Lynx.Term.Bitstring.matchBinary (bin bs) (.integer 10) 8 =
        some (bin hdr, bin r) := matchBinary_prefix bs 10 (by omega)
    have hmb_hdr_app : ∀ tail : List UInt8,
        Lynx.Term.Bitstring.matchBinary (bin (bs ++ tail)) (.integer 10) 8 =
          some (bin hdr, bin (r ++ tail)) := by
      intro tail
      have h := matchBinary_prefix (bs ++ tail) 10 (by simp; omega)
      rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)] at h
      exact h
    have hmt_r := matchTail_aligned r
    have hmb_m : Lynx.Term.Bitstring.matchBinary (bin hdr) (.integer 8) 8 =
        some (bin m, bin lbytes) := matchBinary_prefix hdr 8 (by omega)
    have hmi : Lynx.Term.Bitstring.matchInteger (bin lbytes) (.integer 16) 1 Bool.false Bool.false =
        some (.integer sz, bin []) := by
      have h := Lynx.Term.Bitstring.matchInteger_bytes lbytes []
        (Lynx.Term.Bitstring.valid_aligned _) 16 (by omega)
      rw [List.append_nil] at h; exact h
    have hnot10 : ¬ (bs.length : Int) < 10 := by omega
    have hnot10_app : ∀ tail : List UInt8, ¬ ((bs.length : Int) + (tail.length : Int)) < 10 := by
      intro tail; omega
    by_cases hm_eq : m = magicBytes
    · have hmagic_ne :
          Erlang.erlang.«/=/2» (bin m)
            (.bitstring ⟨#[67, 68, 84, 117, 110, 110, 101, 108]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
          .ok (.atom "false") := by
        rw [hm_eq]; rfl
      by_cases hbig : max < sz
      · right; right
        have hbig' : (max : Int) < (sz : Int) := by omega
        have hdec_err :
            Elixir.Cordial.Wire.CDTunnel.«decode_header/2» (bin hdr) (.integer max) =
              .ok (errTerm (.atom "frame_too_large")) := by
          simp [Elixir.Cordial.Wire.CDTunnel.«decode_header/2»,
            Elixir.Cordial.Wire.CDTunnel.«validate_header/3»,
            Elixir.Cordial.Error.«new/2», errTerm,
            hmax0, hhdr_len, hmb_m, hmi, matchEnd_empty, Lynx.Term.Bitstring.extract,
            hmagic_ne, hbig']
        refine ⟨.atom "frame_too_large", ?_, ?_⟩
        · simp [Elixir.Cordial.Wire.CDTunnel.«take_raw/2»,
            Elixir.Cordial.Wire.CDTunnel.«take_complete_header/2»,
            hmax0, hnot10, hmb_hdr, hmt_r, Lynx.Term.Bitstring.extract, hdec_err, errTerm]
        · intro tail
          have hmt_rt := matchTail_aligned (r ++ tail)
          simp [Elixir.Cordial.Wire.CDTunnel.«take_raw/2»,
            Elixir.Cordial.Wire.CDTunnel.«take_complete_header/2»,
            hmax0, hnot10_app tail, hmb_hdr_app tail, hmt_rt, Lynx.Term.Bitstring.extract,
            hdec_err, errTerm]
      · have hnb : ¬ (max : Int) < (sz : Int) := by omega
        have hdec_hdr :
            Elixir.Cordial.Wire.CDTunnel.«decode_header/2» (bin hdr) (.integer max) =
              .ok (.tuple #[.atom "ok", .map [(.atom "payload_length", .integer sz)]]) := by
          simp [Elixir.Cordial.Wire.CDTunnel.«decode_header/2»,
            Elixir.Cordial.Wire.CDTunnel.«validate_header/3»,
            hmax0, hhdr_len, hmb_m, hmi, matchEnd_empty, Lynx.Term.Bitstring.extract, hmagic_ne, hnb]
        by_cases hshort : r.length < sz
        · right; left
          have hshort' : (r.length : Int) < (sz : Int) := by omega
          refine ⟨by omega, by omega, ?_⟩
          simp [Elixir.Cordial.Wire.CDTunnel.«take_raw/2»,
            Elixir.Cordial.Wire.CDTunnel.«take_complete_header/2»,
            Elixir.Cordial.Wire.CDTunnel.«take_body/3»,
            hmax0, hnot10, hmb_hdr, hmt_r, Lynx.Term.Bitstring.extract,
            hdec_hdr, Lynx.Term.getMapKeys, hshort']
        · left
          have hle_r : sz ≤ r.length := by omega
          have hnot_short : ¬ (r.length : Int) < (sz : Int) := by omega
          let body := r.take sz
          let rem := r.drop sz
          have hbody_len : body.length = sz := by simp [body]; omega
          have hmb_body : Lynx.Term.Bitstring.matchBinary (bin r) (.integer sz) 8 =
              some (bin body, bin rem) := matchBinary_prefix r sz hle_r
          have hmt_rem := matchTail_aligned rem
          have hdec_body :
              Elixir.Cordial.Wire.CDTunnel.«decode_body/2»
                (.map [(.atom "payload_length", .integer sz)]) (bin body) =
                .ok (.tuple #[.atom "ok", bin body]) := by
            have h := decode_body_exact body (by omega)
            rw [hbody_len] at h; exact h
          refine ⟨body, rem, ?_, ?_⟩
          · simp [Elixir.Cordial.Wire.CDTunnel.«take_raw/2»,
              Elixir.Cordial.Wire.CDTunnel.«take_complete_header/2»,
              Elixir.Cordial.Wire.CDTunnel.«take_body/3»,
              hmax0, hnot10, hmb_hdr, hmt_r, Lynx.Term.Bitstring.extract,
              hdec_hdr, Lynx.Term.getMapKeys, hnot_short, hmb_body, hmt_rem, hdec_body]
          · intro tail
            have hnot_short_t : ¬ ((r.length : Int) + (tail.length : Int)) < (sz : Int) := by omega
            have hmb_b_t : Lynx.Term.Bitstring.matchBinary (bin (r ++ tail)) (.integer sz) 8 =
                some (bin body, bin (rem ++ tail)) := by
              have h := matchBinary_prefix (r ++ tail) sz (by simp; omega)
              rw [List.take_append_of_le_length hle_r, List.drop_append_of_le_length hle_r] at h
              exact h
            have hmt_rt := matchTail_aligned (r ++ tail)
            have hmt_rem_t := matchTail_aligned (rem ++ tail)
            simp [Elixir.Cordial.Wire.CDTunnel.«take_raw/2»,
              Elixir.Cordial.Wire.CDTunnel.«take_complete_header/2»,
              Elixir.Cordial.Wire.CDTunnel.«take_body/3»,
              hmax0, hnot10_app tail, hmb_hdr_app tail, hmt_rt, Lynx.Term.Bitstring.extract,
              hdec_hdr, Lynx.Term.getMapKeys, hnot_short_t, hmb_b_t, hmt_rem_t, hdec_body]
    · right; right
      have hmagic_ne :
          Erlang.erlang.«/=/2» (bin m)
            (.bitstring ⟨#[67, 68, 84, 117, 110, 110, 101, 108]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
          .ok (.atom "true") := by
        have hba : (ByteArray.mk m.toArray) ≠ (ByteArray.mk #[67, 68, 84, 117, 110, 110, 101, 108]) := by
          intro heq
          apply hm_eq
          have := congrArg (fun b : ByteArray => b.data.toList) heq
          simpa [magicBytes] using this
        simp [bin, Erlang.erlang.«/=/2», Lynx.Term.binary_compare_eq, hba]
      have hdec_err :
          Elixir.Cordial.Wire.CDTunnel.«decode_header/2» (bin hdr) (.integer max) =
            .ok (errTerm (.atom "bad_cdtunnel_magic")) := by
        simp [Elixir.Cordial.Wire.CDTunnel.«decode_header/2»,
          Elixir.Cordial.Wire.CDTunnel.«validate_header/3»,
          Elixir.Cordial.Error.«new/2», errTerm,
          hmax0, hhdr_len, hmb_m, hmi, matchEnd_empty, Lynx.Term.Bitstring.extract, hmagic_ne]
      refine ⟨.atom "bad_cdtunnel_magic", ?_, ?_⟩
      · simp [Elixir.Cordial.Wire.CDTunnel.«take_raw/2»,
          Elixir.Cordial.Wire.CDTunnel.«take_complete_header/2»,
          hmax0, hnot10, hmb_hdr, hmt_r, Lynx.Term.Bitstring.extract, hdec_err, errTerm]
      · intro tail
        have hmt_rt := matchTail_aligned (r ++ tail)
        simp [Elixir.Cordial.Wire.CDTunnel.«take_raw/2»,
          Elixir.Cordial.Wire.CDTunnel.«take_complete_header/2»,
          hmax0, hnot10_app tail, hmb_hdr_app tail, hmt_rt, Lynx.Term.Bitstring.extract,
          hdec_err, errTerm]

theorem cd_tunnel_take_raw_fragmentation_and_bounds (a b max_frame_size : Lynx.Term)
    (requires :
      Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_take_raw_fragmentation_and_bounds:requires/3»
        a b max_frame_size = .ok Lynx.Term.true) :
    Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_take_raw_fragmentation_and_bounds:ensures/3»
        a b max_frame_size = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_take_raw_fragmentation_and_bounds:requires/3»] at requires
  rcases requires with ⟨⟨⟨habin, hbbin⟩, hmaxint⟩, hmax0⟩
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
  simp at hmax0
  obtain ⟨mn, rfl⟩ := Int.eq_ofNat_of_zero_le hmax0
  rcases abytes with ⟨⟨abs⟩⟩
  rcases bbytes with ⟨⟨bbs⟩⟩
  rcases take_raw_spec abs mn with
    ⟨payload, rest, ha_ok, hab_ok⟩ | ⟨_, _, ha_more⟩ | ⟨detail, ha_err, hab_err⟩
  · have hcomb := hab_ok bbs
    simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_take_raw_fragmentation_and_bounds:ensures/3»,
      show (Lynx.Term.bitstring ⟨abs.toArray⟩ 0 avalid) = bin abs from rfl,
      show (Lynx.Term.bitstring ⟨bbs.toArray⟩ 0 bvalid) = bin bbs from rfl,
      binarySegment_bin, append_bin, Except.bind, hcomb, ha_ok, Erlang.erlang.«=:=/2_self»]
  · rcases take_raw_spec (abs ++ bbs) mn with
      ⟨payload, rest, hcomb, _⟩ | ⟨hb1, hb2, hcomb⟩ | ⟨detail, hcomb, _⟩
    · simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_take_raw_fragmentation_and_bounds:ensures/3»,
        show (Lynx.Term.bitstring ⟨abs.toArray⟩ 0 avalid) = bin abs from rfl,
        show (Lynx.Term.bitstring ⟨bbs.toArray⟩ 0 bvalid) = bin bbs from rfl,
        binarySegment_bin, append_bin, Except.bind, ha_more, hcomb, Erlang.erlang.«=:=/2_self»]
    · have hb1' : (abs.length : Int) + (bbs.length : Int) < 10 + (mn : Int) := by
        simp at hb1; omega
      have hb2' : (abs.length : Int) + (bbs.length : Int) < 65545 := by
        simp at hb2; omega
      simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_take_raw_fragmentation_and_bounds:ensures/3»,
        show (Lynx.Term.bitstring ⟨abs.toArray⟩ 0 avalid) = bin abs from rfl,
        show (Lynx.Term.bitstring ⟨bbs.toArray⟩ 0 bvalid) = bin bbs from rfl,
        binarySegment_bin, append_bin, Except.bind, ha_more, hcomb, hb1', hb2',
        Erlang.erlang.«=:=/2_self»]
    · simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_take_raw_fragmentation_and_bounds:ensures/3»,
        show (Lynx.Term.bitstring ⟨abs.toArray⟩ 0 avalid) = bin abs from rfl,
        show (Lynx.Term.bitstring ⟨bbs.toArray⟩ 0 bvalid) = bin bbs from rfl,
        binarySegment_bin, append_bin, Except.bind, ha_more, hcomb, errTerm,
        Erlang.erlang.«=:=/2_self»]
  · have hcomb := hab_err bbs
    simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_take_raw_fragmentation_and_bounds:ensures/3»,
      show (Lynx.Term.bitstring ⟨abs.toArray⟩ 0 avalid) = bin abs from rfl,
      show (Lynx.Term.bitstring ⟨bbs.toArray⟩ 0 bvalid) = bin bbs from rfl,
      binarySegment_bin, append_bin, Except.bind, hcomb, ha_err, errTerm,
      Erlang.erlang.«=:=/2_self»]

/-! ## MTU, port, and contiguous netmask bounds -/

theorem cd_tunnel_mtu_bounds (answered requested : Lynx.Term)
    (requires :
      Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_mtu_bounds:requires/2»
        answered requested = .ok Lynx.Term.true) :
    Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_mtu_bounds:ensures/2»
        answered requested = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_mtu_bounds:requires/2»] at requires
  rcases requires with ⟨⟨⟨ha_int, ha_min⟩, hr_int⟩, hr_min⟩
  cases answered <;> simp [Erlang.erlang.«is_integer/1»] at ha_int
  rename_i a
  cases requested <;> simp [Erlang.erlang.«is_integer/1»] at hr_int
  rename_i r
  simp at ha_min hr_min
  by_cases hr_lt : r < 65535
  · by_cases ha_lt : a < r
    · simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_mtu_bounds:ensures/2»,
        Elixir.Cordial.Wire.CDTunnel.«negotiate_mtu/2», ha_min, hr_min, hr_lt, ha_lt,
        show a ≤ r by omega, show a ≤ 65535 by omega]
    · simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_mtu_bounds:ensures/2»,
        Elixir.Cordial.Wire.CDTunnel.«negotiate_mtu/2», ha_min, hr_min, hr_lt, ha_lt,
        show r ≤ a by omega, show r ≤ 65535 by omega]
  · by_cases ha_lt : a < 65535
    · simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_mtu_bounds:ensures/2»,
        Elixir.Cordial.Wire.CDTunnel.«negotiate_mtu/2», ha_min, hr_min, hr_lt, ha_lt,
        show a ≤ r by omega, show a ≤ 65535 by omega]
    · simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_mtu_bounds:ensures/2»,
        Elixir.Cordial.Wire.CDTunnel.«negotiate_mtu/2», ha_min, hr_min, hr_lt, ha_lt,
        show (65535 : Int) ≤ a by omega, show (65535 : Int) ≤ r by omega]

theorem cd_tunnel_port_bounds (port : Lynx.Term)
    (requires :
      Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_port_bounds:requires/1» port = .ok Lynx.Term.true) :
    Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_port_bounds:ensures/1» port = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_port_bounds:requires/1»] at requires
  cases port <;> simp [Erlang.erlang.«is_integer/1»] at requires
  rename_i p
  by_cases h1 : 1 ≤ p
  · by_cases h2 : p ≤ 65535
    · simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_port_bounds:ensures/1»,
        Elixir.Cordial.Wire.CDTunnel.«validate_port/1», h1, h2]
    · have hgt : 65535 < p := by omega
      simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_port_bounds:ensures/1»,
        Elixir.Cordial.Wire.CDTunnel.«validate_port/1», Elixir.Cordial.Error.«new/2»,
        Lynx.Term.getMapKeys, h1, h2, hgt]
  · have hlt : p < 1 := by omega
    simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_port_bounds:ensures/1»,
      Elixir.Cordial.Wire.CDTunnel.«validate_port/1», Elixir.Cordial.Error.«new/2»,
      Lynx.Term.getMapKeys, h1, hlt]

private theorem partial_segment_ones_spec (t : Lynx.Term) :
    (∃ k : Nat, k ≤ 15 ∧
      Elixir.Cordial.Wire.CDTunnel.«partial_segment_ones/1» t =
        .ok (.tuple #[.atom "ok", .integer k])) ∨
    Elixir.Cordial.Wire.CDTunnel.«partial_segment_ones/1» t = .ok (.atom "error") := by
  unfold Elixir.Cordial.Wire.CDTunnel.«partial_segment_ones/1»
  cases t with
  | integer z =>
    by_cases h0 : z = 0; · subst h0; left; exact ⟨0, by omega, rfl⟩
    by_cases h1 : z = 32768; · subst h1; left; exact ⟨1, by omega, rfl⟩
    by_cases h2 : z = 49152; · subst h2; left; exact ⟨2, by omega, rfl⟩
    by_cases h3 : z = 57344; · subst h3; left; exact ⟨3, by omega, rfl⟩
    by_cases h4 : z = 61440; · subst h4; left; exact ⟨4, by omega, rfl⟩
    by_cases h5 : z = 63488; · subst h5; left; exact ⟨5, by omega, rfl⟩
    by_cases h6 : z = 64512; · subst h6; left; exact ⟨6, by omega, rfl⟩
    by_cases h7 : z = 65024; · subst h7; left; exact ⟨7, by omega, rfl⟩
    by_cases h8 : z = 65280; · subst h8; left; exact ⟨8, by omega, rfl⟩
    by_cases h9 : z = 65408; · subst h9; left; exact ⟨9, by omega, rfl⟩
    by_cases h10 : z = 65472; · subst h10; left; exact ⟨10, by omega, rfl⟩
    by_cases h11 : z = 65504; · subst h11; left; exact ⟨11, by omega, rfl⟩
    by_cases h12 : z = 65520; · subst h12; left; exact ⟨12, by omega, rfl⟩
    by_cases h13 : z = 65528; · subst h13; left; exact ⟨13, by omega, rfl⟩
    by_cases h14 : z = 65532; · subst h14; left; exact ⟨14, by omega, rfl⟩
    by_cases h15 : z = 65534; · subst h15; left; exact ⟨15, by omega, rfl⟩
    right
    simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  | _ => right; rfl

private theorem scan_netmask_zeros (segs : List Lynx.Term) (acc : Nat) :
    (∃ p : Nat, p ≤ acc ∧
      Elixir.Cordial.Wire.CDTunnel.«scan_netmask_segments/3»
        (Lynx.Term.list segs) (.atom "false") (.integer acc) =
        .ok (.tuple #[.atom "ok", .integer p])) ∨
    Elixir.Cordial.Wire.CDTunnel.«scan_netmask_segments/3»
      (Lynx.Term.list segs) (.atom "false") (.integer acc) =
      .ok (.atom "error") := by
  induction segs generalizing acc with
  | nil => left; exact ⟨acc, Nat.le_refl _, rfl⟩
  | cons s rest ih =>
    by_cases hz : s = .integer 0
    · subst hz
      exact ih acc
    · right
      conv => lhs; unfold Elixir.Cordial.Wire.CDTunnel.«scan_netmask_segments/3»
      simp [Lynx.Term.list]

private theorem scan_netmask_ones (segs : List Lynx.Term) (acc : Nat) :
    (∃ p : Nat, p ≤ acc + 16 * segs.length ∧
      Elixir.Cordial.Wire.CDTunnel.«scan_netmask_segments/3»
        (Lynx.Term.list segs) (.atom "true") (.integer acc) =
        .ok (.tuple #[.atom "ok", .integer p])) ∨
    Elixir.Cordial.Wire.CDTunnel.«scan_netmask_segments/3»
      (Lynx.Term.list segs) (.atom "true") (.integer acc) =
      .ok (.atom "error") := by
  induction segs generalizing acc with
  | nil => left; exact ⟨acc, by simp, rfl⟩
  | cons s rest ih =>
    by_cases hfull : s = .integer 65535
    · subst hfull
      have hstep :
          Elixir.Cordial.Wire.CDTunnel.«scan_netmask_segments/3»
            (Lynx.Term.list (.integer 65535 :: rest)) (.atom "true") (.integer acc) =
          Elixir.Cordial.Wire.CDTunnel.«scan_netmask_segments/3»
            (Lynx.Term.list rest) (.atom "true") (.integer ((acc + 16 : Nat) : Int)) := by
        conv => lhs; unfold Elixir.Cordial.Wire.CDTunnel.«scan_netmask_segments/3»
        simp only [Lynx.Term.list, Erlang.erlang.«+/2_integers», bind, Except.bind,
          show ((acc : Int) + 16) = ((acc + 16 : Nat) : Int) by omega]
      rcases ih (acc + 16) with ⟨p, hp, hok⟩ | herr
      · left; refine ⟨p, by simp; omega, ?_⟩; rw [hstep]; exact hok
      · right; rw [hstep]; exact herr
    · have hstep :
          Elixir.Cordial.Wire.CDTunnel.«scan_netmask_segments/3»
            (Lynx.Term.list (s :: rest)) (.atom "true") (.integer acc) =
          (do
            let r ← Elixir.Cordial.Wire.CDTunnel.«partial_segment_ones/1» s
            match r with
            | .tuple ⟨[.atom "ok", ones_val]⟩ => do
              let next ← Erlang.erlang.«+/2» (.integer acc) ones_val
              Elixir.Cordial.Wire.CDTunnel.«scan_netmask_segments/3»
                (Lynx.Term.list rest) (.atom "false") next
            | .atom "error" => pure (.atom "error")
            | other => Except.error (.error (.tuple #[.atom "case_clause", other]))) := by
        conv => lhs; unfold Elixir.Cordial.Wire.CDTunnel.«scan_netmask_segments/3»
        simp [Lynx.Term.list]
        rfl
      rcases partial_segment_ones_spec s with ⟨k, hk, hpart⟩ | hpart
      · have hrec :
            Elixir.Cordial.Wire.CDTunnel.«scan_netmask_segments/3»
              (Lynx.Term.list (s :: rest)) (.atom "true") (.integer acc) =
            Elixir.Cordial.Wire.CDTunnel.«scan_netmask_segments/3»
              (Lynx.Term.list rest) (.atom "false") (.integer ((acc + k : Nat) : Int)) := by
          rw [hstep, hpart]
          simp only [bind, Except.bind, Erlang.erlang.«+/2_integers»,
            show ((acc : Int) + (k : Int)) = ((acc + k : Nat) : Int) by omega]
        rcases scan_netmask_zeros rest (acc + k) with ⟨p, hp, hok⟩ | herr
        · left; refine ⟨p, by simp; omega, ?_⟩; rw [hrec]; exact hok
        · right; rw [hrec]; exact herr
      · right; rw [hstep, hpart]; rfl

theorem cd_tunnel_netmask_bounds (s1 s2 s3 s4 s5 s6 s7 s8 : Lynx.Term)
    (_requires :
      Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_netmask_bounds:requires/8»
        s1 s2 s3 s4 s5 s6 s7 s8 = .ok Lynx.Term.true) :
    Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_netmask_bounds:ensures/8»
        s1 s2 s3 s4 s5 s6 s7 s8 = .ok Lynx.Term.true := by
  rcases scan_netmask_ones [s1, s2, s3, s4, s5, s6, s7, s8] 0 with ⟨p, hp, hok⟩ | herr
  · have hok' :
        Elixir.Cordial.Wire.CDTunnel.«scan_netmask_segments/3»
          (Lynx.Term.list [s1, s2, s3, s4, s5, s6, s7, s8]) (.atom "true") (.integer 0) =
          .ok (.tuple #[.atom "ok", .integer p]) := hok
    have hle : (p : Int) ≤ 128 := by simp at hp; omega
    have h0 : (0 : Int) ≤ (p : Int) := by omega
    simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_netmask_bounds:ensures/8»,
      Elixir.Cordial.Wire.CDTunnel.«netmask_prefix_length/1», hok', h0, hle]
  · have herr' :
        Elixir.Cordial.Wire.CDTunnel.«scan_netmask_segments/3»
          (Lynx.Term.list [s1, s2, s3, s4, s5, s6, s7, s8]) (.atom "true") (.integer 0) =
          .ok (.atom "error") := herr
    simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_netmask_bounds:ensures/8»,
      Elixir.Cordial.Wire.CDTunnel.«netmask_prefix_length/1»,
      Elixir.Cordial.Error.«new/2», Lynx.Term.getMapKeys, herr']

end CDTunnelProofs
