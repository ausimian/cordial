module

public import Lynx
public import Elixir.Cordial.Error
public import Elixir.Cordial.Wire.CDTunnel
public import Elixir.Cordial.Wire.IPv6Frame
public import Elixir.Cordial.CDTunnelIPv6LawsTest

@[expose] public section

namespace CDTunnelTransitionProofs

private def magicBytes : List UInt8 :=
  [67, 68, 84, 117, 110, 110, 101, 108]

private def bin (bs : List UInt8) : Lynx.Term :=
  .bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)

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

private theorem matchEnd_empty :
    Lynx.Term.Bitstring.matchEnd (bin []) = Bool.true := by
  decide

private theorem erlang_div16 (a : Nat) :
    Erlang.erlang.«div/2» (.integer a) (.integer 16) = .ok (.integer ((a / 16 : Nat) : Int)) := by
  have h : Int.tdiv (a : Int) 16 = ((a / 16 : Nat) : Int) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg a)]; omega
  simp only [Erlang.erlang.«div/2», show (16 : Int) ≠ 0 by decide, ↓reduceIte, h]

theorem cd_tunnel_to_ipv6_transition
    (cd_payload first_byte tc_fl tail_hdr ip_payload trailing cd_max ip_max : Lynx.Term)
    (requires :
      Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_to_ipv6_transition:requires/8»
        cd_payload first_byte tc_fl tail_hdr ip_payload trailing cd_max ip_max = .ok Lynx.Term.true) :
    Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_to_ipv6_transition:ensures/8»
        cd_payload first_byte tc_fl tail_hdr ip_payload trailing cd_max ip_max = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_to_ipv6_transition:requires/8»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcdbin, hcdmint⟩, hcdm0⟩, hcd_le_m⟩, hcd_le_u16⟩, hfint⟩, hf96⟩, hf111⟩, htcbin⟩, htclen⟩, hthbin⟩, hthlen⟩, hipbin⟩, hiplen⟩, htrbin⟩, hipmint⟩, hipmge⟩
  cases cd_payload <;> simp [Erlang.erlang.«is_binary/1»] at hcdbin
  rename_i cdbytes cdtrail cdvalid
  have hcdt0 : cdtrail = 0 := by
    rcases cdtrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hcdbin
  subst hcdt0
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
  cases ip_payload <;> simp [Erlang.erlang.«is_binary/1»] at hipbin
  rename_i ipbytes iptrail ipvalid
  have hipt0 : iptrail = 0 := by
    rcases iptrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at hipbin
  subst hipt0
  cases trailing <;> simp [Erlang.erlang.«is_binary/1»] at htrbin
  rename_i trbytes trtrail trvalid
  have htrt0 : trtrail = 0 := by
    rcases trtrail with ⟨tr, htr⟩; cases tr with | zero => rfl | succ _ => simp at htrbin
  subst htrt0
  cases cd_max <;> simp [Erlang.erlang.«is_integer/1»] at hcdmint
  rename_i cdm
  cases ip_max <;> simp [Erlang.erlang.«is_integer/1»] at hipmint
  rename_i ipm
  simp at hcdm0 hf96 hf111
  obtain ⟨cdmn, rfl⟩ := Int.eq_ofNat_of_zero_le hcdm0
  obtain ⟨fbn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ fb)
  rcases cdbytes with ⟨⟨cdbs⟩⟩
  rcases tcbytes with ⟨⟨tcbs⟩⟩
  rcases thbytes with ⟨⟨thbs⟩⟩
  rcases ipbytes with ⟨⟨ipbs⟩⟩
  rcases trbytes with ⟨⟨trbs⟩⟩
  simp [Erlang.erlang.«byte_size/1», ByteArray.size] at hcd_le_m hcd_le_u16 htclen hthlen hiplen hipmge
  obtain ⟨ipmn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ ipm)
  have htc3 : tcbs.length = 3 := by omega
  have hth34 : thbs.length = 34 := by omega
  -- Step 1: CDTunnel encode_raw
  let cd_hdr := magicBytes ++ u16Bytes cdbs.length
  let cd_frame := magicBytes ++ (u16Bytes cdbs.length ++ cdbs)
  have hcd_frame_eq : cd_frame = cd_hdr ++ cdbs := by simp [cd_frame, cd_hdr, List.append_assoc]
  have hcd_hdr_len : cd_hdr.length = 10 := by simp [cd_hdr, magicBytes, u16Bytes]
  have henc_cd :
      Elixir.Cordial.Wire.CDTunnel.«encode_raw/2» (bin cdbs) (.integer cdmn) =
        .ok (.tuple #[.atom "ok", bin cd_frame]) := by
    have hnb1 : ¬ (cdmn : Int) < (cdbs.length : Int) := by omega
    have hnb2 : ¬ (65535 : Int) < (cdbs.length : Int) := by omega
    simp [Elixir.Cordial.Wire.CDTunnel.«encode_raw/2»,
      integerSegment_magic, integerSegment_u16_big, binarySegment_bin, append_bin,
      Except.bind, hnb1, hnb2, cd_frame]
  -- Step 2: CDTunnel take_raw extracts cdbs and preserves ip_pkt ++ trbs
  let ip_hdr := u8Bytes fbn ++ (tcbs ++ (u16Bytes ipbs.length ++ thbs))
  let ip_pkt := u8Bytes fbn ++ (tcbs ++ (u16Bytes ipbs.length ++ (thbs ++ ipbs)))
  have hip_pkt_eq : ip_pkt = ip_hdr ++ ipbs := by simp [ip_pkt, ip_hdr, List.append_assoc]
  have hip_hdr_len : ip_hdr.length = 40 := by simp [ip_hdr, u8Bytes, u16Bytes, htc3, hth34]
  have hip_pkt_len : ip_pkt.length = 40 + ipbs.length := by rw [hip_pkt_eq]; simp [hip_hdr_len]
  let ip_rest := ip_pkt ++ trbs
  let stream := cd_frame ++ ip_rest
  have hstream_eq : stream = cd_hdr ++ (cdbs ++ ip_rest) := by
    simp [stream, hcd_frame_eq, List.append_assoc]
  have hstream_len : stream.length = 10 + cdbs.length + ip_rest.length := by
    rw [hstream_eq]; simp [hcd_hdr_len]; omega
  have hdec_cd_hdr :
      Elixir.Cordial.Wire.CDTunnel.«decode_header/2» (bin cd_hdr) (.integer cdmn) =
        .ok (.tuple #[.atom "ok", .map [(.atom "payload_length", .integer cdbs.length)]]) := by
    have hmb_m : Lynx.Term.Bitstring.matchBinary (bin cd_hdr) (.integer 8) 8 =
        some (bin magicBytes, bin (u16Bytes cdbs.length)) := by
      have h := matchBinary_prefix cd_hdr 8 (by omega)
      have htake : cd_hdr.take 8 = magicBytes := by
        simp [cd_hdr, List.take_append_of_le_length (show 8 ≤ magicBytes.length by decide),
          List.take_of_length_le (show magicBytes.length ≤ 8 by decide)]
      have hdrop : cd_hdr.drop 8 = u16Bytes cdbs.length := by simp [cd_hdr, magicBytes]
      rw [htake, hdrop] at h; exact h
    have hmi : Lynx.Term.Bitstring.matchInteger (bin (u16Bytes cdbs.length)) (.integer 16) 1 Bool.false Bool.false =
        some (.integer cdbs.length, bin []) := by
      have h := Lynx.Term.Bitstring.matchInteger_bytes (u16Bytes cdbs.length) []
        (Lynx.Term.Bitstring.valid_aligned _) 16 (by simp [u16Bytes])
      rw [u16Bytes_foldl cdbs.length (by omega), List.append_nil] at h; exact h
    have hmagic_ne :
        Erlang.erlang.«/=/2» (bin magicBytes)
          (.bitstring ⟨#[67, 68, 84, 117, 110, 110, 101, 108]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
        .ok (.atom "false") := rfl
    have hnb : ¬ (cdmn : Int) < (cdbs.length : Int) := by omega
    simp [Elixir.Cordial.Wire.CDTunnel.«decode_header/2»,
      Elixir.Cordial.Wire.CDTunnel.«validate_header/3»,
      hcd_hdr_len, hmb_m, hmi, matchEnd_empty, Lynx.Term.Bitstring.extract, hmagic_ne, hnb]
  have htake_cd :
      Elixir.Cordial.Wire.CDTunnel.«take_raw/2» (bin stream) (.integer cdmn) =
        .ok (.tuple #[.atom "ok", bin cdbs, bin ip_rest]) := by
    have hmb_hdr : Lynx.Term.Bitstring.matchBinary (bin stream) (.integer 10) 8 =
        some (bin cd_hdr, bin (cdbs ++ ip_rest)) := by
      have h := matchBinary_prefix stream 10 (by rw [hstream_eq]; simp [hcd_hdr_len])
      rw [hstream_eq, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega),
        List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
        List.nil_append] at h
      simpa [hstream_eq] using h
    have hmt_r := matchTail_aligned (cdbs ++ ip_rest)
    have hmb_b : Lynx.Term.Bitstring.matchBinary (bin (cdbs ++ ip_rest)) (.integer cdbs.length) 8 =
        some (bin cdbs, bin ip_rest) := by
      have h := matchBinary_prefix (cdbs ++ ip_rest) cdbs.length (by simp)
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _),
        List.drop_append_of_le_length (Nat.le_refl _), List.drop_eq_nil_of_le (Nat.le_refl _),
        List.nil_append] at h
      exact h
    have hmt_ir := matchTail_aligned ip_rest
    have hdec_body :
        Elixir.Cordial.Wire.CDTunnel.«decode_body/2»
          (.map [(.atom "payload_length", .integer cdbs.length)]) (bin cdbs) =
          .ok (.tuple #[.atom "ok", bin cdbs]) := by
      have hle : (cdbs.length : Int) ≤ 65535 := by omega
      simp [Elixir.Cordial.Wire.CDTunnel.«decode_body/2», Lynx.Term.getMapKeys, hle]
    have hkeys_cd :
        Lynx.Term.getMapKeys [.atom "payload_length"]
          (.map [(.atom "payload_length", .integer cdbs.length)]) = [.integer cdbs.length] := by
      simp [Lynx.Term.getMapKeys]
    simp only [Elixir.Cordial.Wire.CDTunnel.«take_raw/2»,
      Elixir.Cordial.Wire.CDTunnel.«take_complete_header/2»,
      Elixir.Cordial.Wire.CDTunnel.«take_body/3»,
      is_binary_bin, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2_integers»,
      Int.natCast_nonneg, ↓reduceIte, Lynx.Except.guard, Lynx.Except.andAlso,
      Lynx.Except.tryWith, Lynx.Term.true, Lynx.Term.false, byte_size_bin, hstream_len,
      Erlang.erlang.«</2_integers», List.length_append, Int.natCast_add,
      show ((10 : Nat) : Int) = 10 from rfl,
      show ¬ ((10 : Int) + (cdbs.length : Int) + (ip_rest.length : Int) < 10) by omega,
      show ¬ ((cdbs.length : Int) + (ip_rest.length : Int) < (cdbs.length : Int)) by omega,
      hmb_hdr, hmt_r, Lynx.Term.Bitstring.extract,
      hdec_cd_hdr, hkeys_cd, hmb_b, hmt_ir, hdec_body,
      bind, Except.bind, pure, Except.pure]
  -- Step 3: IPv6Frame take_raw extracts ip_pkt and preserves trbs
  have hdec_ip_hdr :
      Elixir.Cordial.Wire.IPv6Frame.«decode_header/2» (bin ip_hdr) (.integer ipmn) =
        .ok (.tuple #[.atom "ok", .map [
          (.atom "payload_length", .integer ipbs.length),
          (.atom "total_length", .integer (40 + ipbs.length))]]) := by
    have hge40 : (40 : Int) ≤ (ipmn : Int) := by omega
    have hhdr_cons : ip_hdr = UInt8.ofNat (fbn % 256) :: (tcbs ++ (u16Bytes ipbs.length ++ thbs)) := rfl
    have hfb_toNat : (UInt8.ofNat (fbn % 256)).toNat = fbn := by
      rw [ui8_ofNat_toNat (fbn % 256) (Nat.mod_lt _ (by decide))]
      exact Nat.mod_eq_of_lt (by omega)
    have hmi0 : Lynx.Term.Bitstring.matchInteger (bin ip_hdr) (.integer 8) 1 Bool.false Bool.false =
        some (.integer fbn, bin (tcbs ++ (u16Bytes ipbs.length ++ thbs))) := by
      rw [hhdr_cons]
      have h := matchInteger_byte_bin (UInt8.ofNat (fbn % 256)) (tcbs ++ (u16Bytes ipbs.length ++ thbs))
      rw [hfb_toNat] at h; exact h
    have hmb_tc : Lynx.Term.Bitstring.matchBinary (bin (tcbs ++ (u16Bytes ipbs.length ++ thbs))) (.integer 3) 8 =
        some (bin tcbs, bin (u16Bytes ipbs.length ++ thbs)) := by
      have h := matchBinary_prefix (tcbs ++ (u16Bytes ipbs.length ++ thbs)) 3 (by simp [htc3])
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
        List.nil_append] at h
      exact h
    have hmi_pl : Lynx.Term.Bitstring.matchInteger (bin (u16Bytes ipbs.length ++ thbs)) (.integer 16) 1 Bool.false Bool.false =
        some (.integer ipbs.length, bin thbs) := by
      have h := Lynx.Term.Bitstring.matchInteger_bytes (u16Bytes ipbs.length) thbs
        (Lynx.Term.Bitstring.valid_aligned _) 16 (by simp [u16Bytes])
      rw [u16Bytes_foldl ipbs.length (by omega)] at h; exact h
    have hmt34 : Lynx.Term.Bitstring.matchTail (bin thbs) (.integer 34) 8 = Bool.true := by
      simpa [hth34] using matchTail_size thbs
    have hdiv : Erlang.erlang.«div/2» (.integer fbn) (.integer 16) = .ok (.integer 6) := by
      have h := erlang_div16 fbn
      have h6 : fbn / 16 = 6 := by omega
      rw [h6] at h; exact h
    have hnb : ¬ ((ipmn : Int) < 40 + (ipbs.length : Int)) := by omega
    simp only [Elixir.Cordial.Wire.IPv6Frame.«decode_header/2»,
      is_binary_bin, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2_integers»,
      hge40, ↓reduceIte, Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.tryWith,
      Lynx.Term.true, Lynx.Term.false, byte_size_bin, hip_hdr_len,
      show ((40 : Nat) : Int) = 40 from rfl,
      Erlang.erlang.«</2_integers», Erlang.erlang.«>/2_integers»,
      show ¬ ((40 : Int) < 40) by omega,
      hmi0, hmb_tc, hmi_pl, hmt34, Lynx.Term.Bitstring.extract, hdiv,
      Erlang.erlang.«+/2_integers», Erlang.erlang.«/=/2_integers»,
      hnb, bind, Except.bind, pure, Except.pure]
  have htake_ip :
      Elixir.Cordial.Wire.IPv6Frame.«take_raw/2» (bin ip_rest) (.integer ipmn) =
        .ok (.tuple #[.atom "ok", bin ip_pkt, bin trbs]) := by
    have hge40 : (40 : Int) ≤ (ipmn : Int) := by omega
    have hmb_hdr : Lynx.Term.Bitstring.matchBinary (bin ip_rest) (.integer 40) 8 =
        some (bin ip_hdr, bin (ipbs ++ trbs)) := by
      have h := matchBinary_prefix ip_rest 40 (by simp [ip_rest, hip_pkt_len]; omega)
      have h1 : ip_rest = ip_hdr ++ (ipbs ++ trbs) := by simp [ip_rest, hip_pkt_eq, List.append_assoc]
      rw [h1, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega),
        List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
        List.nil_append] at h
      simpa [h1] using h
    have hmt_r := matchTail_aligned (ipbs ++ trbs)
    have hmb_pkt : Lynx.Term.Bitstring.matchBinary (bin ip_rest) (.integer (40 + ipbs.length)) 8 =
        some (bin ip_pkt, bin trbs) := by
      have h := matchBinary_prefix ip_rest (40 + ipbs.length) (by simp [ip_rest, hip_pkt_len])
      rw [show ip_rest = ip_pkt ++ trbs from rfl,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
        List.nil_append] at h
      simpa [Int.natCast_add] using h
    have hmt_tr := matchTail_aligned trbs
    have hip_rest_len : ip_rest.length = 40 + ipbs.length + trbs.length := by
      simp [ip_rest, hip_pkt_len]
    have hkeys_ip :
        Lynx.Term.getMapKeys [.atom "payload_length", .atom "total_length"]
          (.map [(.atom "payload_length", .integer ipbs.length),
                 (.atom "total_length", .integer (40 + (ipbs.length : Int)))]) =
          [.integer ipbs.length, .integer (40 + (ipbs.length : Int))] := by
      simp [Lynx.Term.getMapKeys]
    simp only [Elixir.Cordial.Wire.IPv6Frame.«take_raw/2»,
      Elixir.Cordial.Wire.IPv6Frame.«take_complete_header/2»,
      Elixir.Cordial.Wire.IPv6Frame.«take_packet/3»,
      is_binary_bin, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2_integers»,
      hge40, ↓reduceIte, Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.tryWith,
      Lynx.Term.true, Lynx.Term.false, byte_size_bin, hip_rest_len,
      Erlang.erlang.«==/2_integers», Erlang.erlang.«</2_integers»,
      List.length_append, Int.natCast_add,
      show ((40 : Nat) : Int) = 40 from rfl,
      show ¬ ((40 : Int) + (ipbs.length : Int) + (trbs.length : Int) = 0) by omega,
      show ¬ ((40 : Int) + (ipbs.length : Int) + (trbs.length : Int) < 40) by omega,
      show ¬ ((ipbs.length : Int) + (trbs.length : Int) < (ipbs.length : Int)) by omega,
      hmb_hdr, hmt_r, Lynx.Term.Bitstring.extract,
      hdec_ip_hdr, hkeys_ip, hmb_pkt, hmt_tr, bind, Except.bind, pure, Except.pure]
  simp [Elixir.Cordial.CDTunnelIPv6LawsTest.«cd_tunnel_to_ipv6_transition:ensures/8»,
    show (Lynx.Term.bitstring ⟨cdbs.toArray⟩ 0 cdvalid) = bin cdbs from rfl,
    show (Lynx.Term.bitstring ⟨tcbs.toArray⟩ 0 tcvalid) = bin tcbs from rfl,
    show (Lynx.Term.bitstring ⟨thbs.toArray⟩ 0 thvalid) = bin thbs from rfl,
    show (Lynx.Term.bitstring ⟨ipbs.toArray⟩ 0 ipvalid) = bin ipbs from rfl,
    show (Lynx.Term.bitstring ⟨trbs.toArray⟩ 0 trvalid) = bin trbs from rfl,
    integerSegment_u8_big, integerSegment_u16_big, binarySegment_bin, append_bin, Except.bind,
    show u8Bytes fbn ++ (tcbs ++ (u16Bytes ipbs.length ++ (thbs ++ ipbs))) = ip_pkt from rfl,
    henc_cd,
    show cd_frame ++ (ip_pkt ++ trbs) = stream from rfl,
    htake_cd, Erlang.erlang.«=:=/2_self», htake_ip]

end CDTunnelTransitionProofs
