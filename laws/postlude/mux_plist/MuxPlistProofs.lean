module

public import Lynx
public import Elixir.Cordial.Wire.MuxFrame
public import Elixir.Cordial.WireLawsTest

@[expose] public section

set_option maxHeartbeats 1000000

namespace MuxPlistProofs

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

private theorem mux_raw_roundtrip_helper (vn mn tn : Nat) (bs : List UInt8)
    (hv : vn < 2 ^ 32) (hm : mn < 2 ^ 32) (ht : tn < 2 ^ 32) (hlen : bs.length ≤ 16777200) :
    ∃ bin : Lynx.Term,
      Elixir.Cordial.Wire.MuxFrame.«encode_raw/5»
        (.integer vn) (.integer mn) (.integer tn)
        (.bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
        (.integer 16777216) =
        .ok (.tuple #[.atom "ok", bin]) ∧
      Elixir.Cordial.Wire.MuxFrame.«decode_raw/2» bin (.integer 16777216) =
        .ok (.tuple #[.atom "ok",
          .tuple #[.integer vn, .integer mn, .integer tn,
            .bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)]]) := by
  have hsz_lt : 16 + bs.length < 2 ^ 32 := by omega
  let total := 16 + bs.length
  let tail3 : List UInt8 := u32Bytes tn ++ bs
  let tail2 : List UInt8 := u32Bytes mn ++ tail3
  let tail1 : List UInt8 := u32Bytes vn ++ tail2
  let full : List UInt8 := u32Bytes total ++ tail1
  refine ⟨.bitstring ⟨full.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _), ?_, ?_⟩
  · have hv0 : (0 : Int) ≤ (vn : Int) := by omega
    have hvmax : (vn : Int) ≤ 4294967295 := by omega
    have hm0 : (0 : Int) ≤ (mn : Int) := by omega
    have hmmax : (mn : Int) ≤ 4294967295 := by omega
    have ht0 : (0 : Int) ≤ (tn : Int) := by omega
    have htmax : (tn : Int) ≤ 4294967295 := by omega
    have hnot_max : ¬ (16777216 : Int) < (total : Int) := by omega
    have hnot_big : ¬ (4294967295 : Int) < (total : Int) := by omega
    have hsz_eq : (ByteArray.mk bs.toArray).size = bs.length := by simp [ByteArray.size]
    have htotal : (16 : Int) + (bs.length : Int) = (total : Int) := by omega
    have hpayload_aligned := Lynx.Term.Bitstring.binarySegment_aligned ⟨bs.toArray⟩
    simp [Elixir.Cordial.Wire.MuxFrame.«encode_raw/5»,
      Erlang.erlang.«is_integer/1», Erlang.erlang.«is_binary/1», Erlang.erlang.«byte_size/1»,
      hv0, hvmax, hm0, hmmax, ht0, htmax, hsz_eq, htotal, hnot_max, hnot_big,
      integerSegment_u32_little, hpayload_aligned]
    simp [Except.bind, Lynx.Term.Bitstring.append_bytes, full, tail1, tail2, tail3]
  · have hnot_max : ¬ (16777216 : Int) < (total : Int) := by omega
    have hnot_lt16 : ¬ (total : Int) < 16 := by omega
    have hnot_lt_bs : ¬ (bs.length : Int) < (bs.length : Int) := by omega
    have hsz_eq : (ByteArray.mk bs.toArray).size = bs.length := by simp [ByteArray.size]
    have hfull_len : (ByteArray.mk full.toArray).size = total := by
      simp [ByteArray.size, full, tail1, tail2, tail3, u32Bytes, total]; omega
    have hnot_full_lt16 : ¬ ((ByteArray.mk full.toArray).size : Int) < 16 := by
      rw [hfull_len]; omega
    have hsub : ((total : Int) - 16) = (bs.length : Int) := by omega
    have hmi0 :
        Lynx.Term.Bitstring.matchInteger
          (.bitstring ⟨full.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
          (.integer 32) 1 Bool.false Bool.true =
        some (.integer total,
          .bitstring ⟨tail1.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
      have h := Lynx.Term.Bitstring.matchInteger_little_bytes
        (u32Bytes total) tail1 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32Bytes])
      rw [u32Bytes_foldr total hsz_lt] at h; exact h
    have hmi1 :
        Lynx.Term.Bitstring.matchInteger
          (.bitstring ⟨tail1.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
          (.integer 32) 1 Bool.false Bool.true =
        some (.integer vn,
          .bitstring ⟨tail2.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
      have h := Lynx.Term.Bitstring.matchInteger_little_bytes
        (u32Bytes vn) tail2 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32Bytes])
      rw [u32Bytes_foldr vn hv] at h; exact h
    have hmi2 :
        Lynx.Term.Bitstring.matchInteger
          (.bitstring ⟨tail2.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
          (.integer 32) 1 Bool.false Bool.true =
        some (.integer mn,
          .bitstring ⟨tail3.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
      have h := Lynx.Term.Bitstring.matchInteger_little_bytes
        (u32Bytes mn) tail3 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32Bytes])
      rw [u32Bytes_foldr mn hm] at h; exact h
    have hmi3 :
        Lynx.Term.Bitstring.matchInteger
          (.bitstring ⟨tail3.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
          (.integer 32) 1 Bool.false Bool.true =
        some (.integer tn,
          .bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
      have h := Lynx.Term.Bitstring.matchInteger_little_bytes
        (u32Bytes tn) bs (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32Bytes])
      rw [u32Bytes_foldr tn ht] at h; exact h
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
    simp only [Elixir.Cordial.Wire.MuxFrame.«decode_raw/2»,
      Elixir.Cordial.Wire.MuxFrame.«take_raw/2»,
      Erlang.erlang.«is_binary/1», Erlang.erlang.«byte_size/1»,
      hmi0, hmi1, hmi2, hmi3, Lynx.Term.Bitstring.extract, hmt_bs]
    simp [hnot_full_lt16, hnot_lt16, hnot_max, hsz_eq, hsub, hmb, hnot_lt_bs,
      Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.bitSize]
    rfl

private theorem exactEq_tuple2_ok (a b : Lynx.Term)
    (h : Lynx.Term.compareExact (Lynx.Term.fuel a b) a b = .eq) :
    Erlang.erlang.«=:=/2» (.tuple #[.atom "ok", a]) (.tuple #[.atom "ok", b]) =
      .ok Lynx.Term.true := by
  simp only [Erlang.erlang.«=:=/2», Lynx.Term.equalExact_eq_decide]
  have heq : Lynx.Term.compareExact (Lynx.Term.fuel (.tuple #[.atom "ok", a]) (.tuple #[.atom "ok", b]))
      (.tuple #[.atom "ok", a]) (.tuple #[.atom "ok", b]) = .eq := by
    rw [Lynx.Term.compareExact_step]
    simp [Lynx.Term.Compare.compareStep, List.compareLex, h]
  simp [heq]

private theorem exactEq_plist_map (tag decoded payload : Lynx.Term)
    (h : Lynx.Term.compareExact (Lynx.Term.fuel decoded payload) decoded payload = .eq) :
    Lynx.Term.compareExact
      (Lynx.Term.fuel
        (.map [(.atom "tag", tag), (.atom "payload", decoded)])
        (.map [(.atom "tag", tag), (.atom "payload", payload)]))
      (.map [(.atom "tag", tag), (.atom "payload", decoded)])
      (.map [(.atom "tag", tag), (.atom "payload", payload)]) = .eq := by
  apply Lynx.Term.map_compareExact_eq_of_lookup
  intro q
  simp only [Lynx.Term.mapLookup, List.find?]
  cases Lynx.Term.equalExact (q.fuel (Lynx.Term.atom "tag")) q (Lynx.Term.atom "tag")
  · cases Lynx.Term.equalExact (q.fuel (Lynx.Term.atom "payload")) q (Lynx.Term.atom "payload")
    · exact Option.Rel.none
    · exact Option.Rel.some h
  · exact Option.Rel.some (by simp [Lynx.Term.compareExact_self])

private theorem exactEq_ok_inv {dv payload : Lynx.Term}
    (h : Erlang.erlang.«=:=/2» dv (.tuple #[.atom "ok", payload]) = .ok Lynx.Term.true) :
    ∃ decoded : Lynx.Term,
      dv = .tuple #[.atom "ok", decoded] ∧
      Lynx.Term.compareExact (Lynx.Term.fuel decoded payload) decoded payload = .eq := by
  simp only [Erlang.erlang.«=:=/2», Lynx.Term.equalExact_eq_decide] at h
  have hce : Lynx.Term.compareExact (Lynx.Term.fuel dv (.tuple #[.atom "ok", payload]))
      dv (.tuple #[.atom "ok", payload]) = .eq := by
    by_cases he : Lynx.Term.compareExact (Lynx.Term.fuel dv (.tuple #[.atom "ok", payload]))
        dv (.tuple #[.atom "ok", payload]) = .eq
    · exact he
    · simp [he] at h
  cases dv with
  | tuple elems =>
    rcases elems with ⟨l⟩
    cases l with
    | nil =>
      rw [Lynx.Term.compareExact_step] at hce
      simp [Lynx.Term.Compare.compareStep] at hce
    | cons a l1 =>
      cases l1 with
      | nil =>
        rw [Lynx.Term.compareExact_step] at hce
        simp [Lynx.Term.Compare.compareStep] at hce
      | cons decoded l2 =>
        cases l2 with
        | cons _ _ =>
          rw [Lynx.Term.compareExact_step] at hce
          simp [Lynx.Term.Compare.compareStep] at hce
        | nil =>
          rw [Lynx.Term.compareExact_step] at hce
          simp only [Lynx.Term.Compare.compareStep, List.compareLex] at hce
          have hsz :
              compare ({ toList := [a, decoded] } : Array Lynx.Term).size
                (#[Lynx.Term.atom "ok", payload] : Array Lynx.Term).size = Ordering.eq := rfl
          rw [hsz] at hce
          simp only [Ordering.then] at hce
          cases ha : Lynx.Term.compareExact (Lynx.Term.fuel a (.atom "ok")) a (.atom "ok") with
          | lt => simp [ha] at hce
          | gt => simp [ha] at hce
          | eq =>
            have ha_eq : a = .atom "ok" := (Lynx.Term.compareExact_eq_atom a "ok").mp ha
            subst ha_eq
            cases hd : Lynx.Term.compareExact (Lynx.Term.fuel decoded payload) decoded payload with
            | lt => simp [ha, hd] at hce
            | gt => simp [ha, hd] at hce
            | eq => exact ⟨decoded, rfl, hd⟩
  | _ =>
    rw [Lynx.Term.compareExact_step] at hce
    simp [Lynx.Term.Compare.compareStep] at hce

theorem mux_frame_plist_roundtrip {funTable} (tag payload : Lynx.Term)
    (requires :
      ∃ bound : Nat,
        ∀ depth : Nat,
          bound ≤ depth →
            Lynx.apply Elixir.Cordial.WireLawsTest.«mux_frame_plist_roundtrip:requires/2»
              funTable depth tag payload = Except.ok Lynx.Term.true) :
    ∃ bound : Nat,
      ∀ depth : Nat,
        bound ≤ depth →
          Lynx.apply Elixir.Cordial.WireLawsTest.«mux_frame_plist_roundtrip:ensures/2»
            funTable depth tag payload = Except.ok Lynx.Term.true := by
  rcases requires with ⟨bound, hreq⟩
  refine ⟨bound, fun depth hdepth => ?_⟩
  have hr := hreq depth hdepth
  simp only [Lynx.apply] at hr ⊢
  simp [Elixir.Cordial.WireLawsTest.«mux_frame_plist_roundtrip:requires/2»] at hr
  rcases hr with ⟨⟨⟨htint, ht0⟩, htmax⟩, hpealist⟩
  cases tag <;> simp [Erlang.erlang.«is_integer/1»] at htint
  rename_i t
  simp at ht0 htmax
  obtain ⟨tn, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have ht_lt : tn < 2 ^ 32 := by omega
  generalize henc_xml :
    Elixir.Pealist.«encode_xml/1» (Lynx.Dispatcher.ofTable funTable depth) payload = encRes at hpealist
  cases encRes with
  | error e => simp at hpealist
  | ok v =>
    cases v with
    | tuple elems =>
      rcases elems with ⟨l⟩
      cases l with
      | nil => simp at hpealist
      | cons a l1 =>
        cases a <;> simp at hpealist
        rename_i s
        by_cases hs : s = "ok"
        · subst hs
          cases l1 with
          | nil => simp at hpealist
          | cons xml l2 =>
            cases l2 with
            | cons _ _ => simp at hpealist
            | nil =>
              simp at hpealist
              rcases hpealist with ⟨⟨hxml_bin, hxml_len⟩, hxml_dec⟩
              cases xml <;> simp [Erlang.erlang.«is_binary/1»] at hxml_bin
              rename_i bytes trailing valid
              have htr0 : trailing = 0 := by
                rcases trailing with ⟨tr, htr⟩
                cases tr with
                | zero => rfl
                | succ _ => simp at hxml_bin
              subst htr0
              rcases bytes with ⟨⟨bs⟩⟩
              simp [Erlang.erlang.«byte_size/1», ByteArray.size] at hxml_len
              have hlen_bs : bs.length ≤ 16777200 := by omega
              obtain ⟨bin, henc_raw, hdec_raw⟩ :=
                mux_raw_roundtrip_helper 1 8 tn bs (by omega) (by omega) ht_lt hlen_bs
              generalize hdec_xml :
                Elixir.Pealist.«decode/1»
                  (.bitstring ⟨bs.toArray⟩ 0 valid) = decRes at hxml_dec
              cases decRes with
              | error e => simp at hxml_dec
              | ok dv =>
                obtain ⟨decoded, rfl, hdec_eq⟩ := exactEq_ok_inv hxml_dec
                have hmax_guard :
                    Lynx.Except.andAlso (Erlang.erlang.«is_integer/1» (.integer 16777216))
                      (Erlang.erlang.«>=/2» (.integer 16777216) (.integer 16)) =
                    .ok Lynx.Term.true := rfl
                have hguard_true : ∀ (onTrue onFalse : Unit → Except Lynx.Exception Lynx.Term),
                    Lynx.Except.guard (.ok Lynx.Term.true) onTrue onFalse = onTrue () :=
                  fun _ _ => rfl
                have henc_raw' :
                    Elixir.Cordial.Wire.MuxFrame.«encode_raw/5»
                      (.integer 1) (.integer 8) (.integer tn)
                      (.bitstring ⟨bs.toArray⟩ 0 valid) (.integer 16777216) =
                    .ok (.tuple #[.atom "ok", bin]) := henc_raw
                have hdec_raw' :
                    Elixir.Cordial.Wire.MuxFrame.«decode_raw/2» bin (.integer 16777216) =
                    .ok (.tuple #[.atom "ok",
                      .tuple #[.integer 1, .integer 8, .integer tn,
                        .bitstring ⟨bs.toArray⟩ 0 valid]]) := hdec_raw
                simp only [Elixir.Cordial.WireLawsTest.«mux_frame_plist_roundtrip:ensures/2»,
                  Elixir.Cordial.Wire.MuxFrame.«encode_plist/2»,
                  Elixir.Cordial.Wire.MuxFrame.«encode_plist/3»,
                  Elixir.Cordial.Wire.MuxFrame.«decode_plist/1»,
                  Elixir.Cordial.Wire.MuxFrame.«decode_plist/2»,
                  Elixir.Cordial.Wire.MuxFrame.«decode_raw_plist/1»,
                  hmax_guard, hguard_true,
                  bind, Except.bind, pure, Except.pure,
                  henc_xml, henc_raw', hdec_raw', hdec_xml]
                exact exactEq_tuple2_ok _ _ (exactEq_plist_map (.integer tn) decoded payload hdec_eq)
        · simp [hs] at hpealist
    | _ => simp at hpealist

theorem mux_frame_plist_rejects_bad_header
    (version message tag payload : Lynx.Term)
    (requires :
      Elixir.Cordial.WireLawsTest.«mux_frame_plist_rejects_bad_header:requires/4»
        version message tag payload = Except.ok Lynx.Term.true) :
    Elixir.Cordial.WireLawsTest.«mux_frame_plist_rejects_bad_header:ensures/4»
      version message tag payload = Except.ok Lynx.Term.true := by
  simp [Elixir.Cordial.WireLawsTest.«mux_frame_plist_rejects_bad_header:requires/4»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hv0⟩, hvmax⟩, hm⟩, hm0⟩, hmmax⟩, ht⟩, ht0⟩, htmax⟩, hbin⟩, hlen⟩, hbad⟩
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
  have hlen_bs : bs.length ≤ 16777200 := by simp [ByteArray.size] at hlen; omega
  obtain ⟨bin, henc_raw, hdec_raw⟩ :=
    mux_raw_roundtrip_helper vn mn tn bs (by omega) (by omega) (by omega) hlen_bs
  have hne : ¬ ((vn : Int) = 1 ∧ (mn : Int) = 8) := by
    simp at hbad
    omega
  have hraw_err :
      Elixir.Cordial.Wire.MuxFrame.«decode_raw_plist/1»
        (.tuple #[.integer vn, .integer mn, .integer tn,
          .bitstring ⟨bs.toArray⟩ 0 valid]) =
      (do
        let err ← Elixir.Cordial.Error.«new/2» (.atom "invalid_frame")
          (.tuple #[.atom "unexpected_mux_header", .integer vn, .integer mn])
        pure (.tuple #[.atom "error", err])) := by
    unfold Elixir.Cordial.Wire.MuxFrame.«decode_raw_plist/1»
    split
    · rename_i hmatch
      injection hmatch with hlist
      injection hlist with hlist
      simp at hlist
      exact absurd ⟨hlist.1, hlist.2.1⟩ hne
    · rename_i hmatch
      injection hmatch with hlist
      injection hlist with hlist
      simp at hlist
      rw [hlist.1, hlist.2.1]
    · rename_i hnot1 hnot2
      exact absurd rfl (hnot2 (.integer vn) (.integer mn) (.integer tn) (.bitstring ⟨bs.toArray⟩ 0 valid))
  simp only [
    Elixir.Cordial.WireLawsTest.«mux_frame_plist_rejects_bad_header:ensures/4»,
    Elixir.Cordial.Wire.MuxFrame.«encode_raw/4»,
    Elixir.Cordial.Wire.MuxFrame.«decode_plist/1»,
    Elixir.Cordial.Wire.MuxFrame.«decode_plist/2»,
    bind, Except.bind, pure, Except.pure,
    henc_raw, hdec_raw, hraw_err, Elixir.Cordial.Error.«new/2»]
  simp

private def bytesTerm (bs : Array UInt8) : Lynx.Term :=
  .bitstring ⟨bs⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)

private def kMsgBytes : List UInt8 := [77, 101, 115, 115, 97, 103, 101, 84, 121, 112, 101] -- "MessageType"
private def vResBytes : List UInt8 := [82, 101, 115, 117, 108, 116] -- "Result"
private def kNumBytes : List UInt8 := [78, 117, 109, 98, 101, 114] -- "Number"

private def resultPayload : Lynx.Term :=
  .map [(bytesTerm kMsgBytes.toArray, bytesTerm vResBytes.toArray),
        (bytesTerm kNumBytes.toArray, .integer 0)]

private def xmlHeaderBytes : List UInt8 :=
  [60, 63, 120, 109, 108, 32, 118, 101, 114, 115, 105, 111, 110, 61, 34, 49, 46, 48, 34, 32,
   101, 110, 99, 111, 100, 105, 110, 103, 61, 34, 85, 84, 70, 45, 56, 34, 63, 62, 10, 60, 33,
   68, 79, 67, 84, 89, 80, 69, 32, 112, 108, 105, 115, 116, 32, 80, 85, 66, 76, 73, 67, 32,
   34, 45, 47, 47, 65, 112, 112, 108, 101, 47, 47, 68, 84, 68, 32, 80, 76, 73, 83, 84, 32, 49,
   46, 48, 47, 47, 69, 78, 34, 32, 34, 104, 116, 116, 112, 58, 47, 47, 119, 119, 119, 46, 97,
   112, 112, 108, 101, 46, 99, 111, 109, 47, 68, 84, 68, 115, 47, 80, 114, 111, 112, 101, 114,
   116, 121, 76, 105, 115, 116, 45, 49, 46, 48, 46, 100, 116, 100, 34, 62, 10, 60, 112, 108,
   105, 115, 116, 32, 118, 101, 114, 115, 105, 111, 110, 61, 34, 49, 46, 48, 34, 62, 10, 60,
   100, 105, 99, 116, 62, 10]

private def xmlEntryMsgBytes : List UInt8 :=
  [9, 60, 107, 101, 121, 62, 77, 101, 115, 115, 97, 103, 101, 84, 121, 112, 101, 60, 47, 107,
   101, 121, 62, 10, 9, 60, 115, 116, 114, 105, 110, 103, 62, 82, 101, 115, 117, 108, 116, 60,
   47, 115, 116, 114, 105, 110, 103, 62, 10]

private def xmlEntryNumBytes : List UInt8 :=
  [9, 60, 107, 101, 121, 62, 78, 117, 109, 98, 101, 114, 60, 47, 107, 101, 121, 62, 10, 9, 60,
   105, 110, 116, 101, 103, 101, 114, 62, 48, 60, 47, 105, 110, 116, 101, 103, 101, 114, 62, 10]

private def xmlFooterBytes : List UInt8 :=
  [60, 47, 100, 105, 99, 116, 62, 10, 60, 47, 112, 108, 105, 115, 116, 62, 10]

private theorem matchTail_all_bytes (bs : List UInt8) :
    Lynx.Term.Bitstring.matchTail (bytesTerm bs.toArray) (.atom "all") 8 = Bool.true := by
  simp only [bytesTerm, Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.bitSize]
  by_cases h0 : (ByteArray.mk bs.toArray).size = 0 <;> simp [h0]

private theorem matchUtf8_ascii_cons (b : UInt8) (rest : List UInt8) (h : b.toNat < 128) :
    Lynx.Term.Bitstring.matchUtf8 (bytesTerm (b :: rest).toArray) =
      some (.integer b.toNat, bytesTerm rest.toArray) := by
  obtain ⟨encoded, hseg, _, hmatch⟩ :=
    Lynx.Term.Bitstring.matchUtf8_construct b.toNat (Lynx.Term.Bitstring.toBits ⟨rest.toArray⟩ 0)
      (by omega) (Or.inl (by omega))
  rw [Lynx.Term.Bitstring.utf8Segment_ascii b h] at hseg
  injection hseg with hbits
  have happ := Lynx.Term.Bitstring.append_bytes [b] rest
  have happ2 := Lynx.Term.Bitstring.append_bits encoded (Lynx.Term.Bitstring.toBits ⟨rest.toArray⟩ 0)
  rw [← hbits, Lynx.Term.Bitstring.ofBits_toBits_aligned] at happ2
  rw [happ] at happ2
  injection happ2 with heq
  rw [← heq] at hmatch
  simpa [bytesTerm, Lynx.Term.Bitstring.ofBits_toBits_aligned] using hmatch

private theorem valid_utf8_ascii (bs : List UInt8) (h : ∀ b ∈ bs, b.toNat < 128) :
    Elixir.Pealist.Internal.Utf16.«valid_utf8?/1» (bytesTerm bs.toArray) = .ok (.atom "true") := by
  induction bs with
  | nil =>
    rw [Elixir.Pealist.Internal.Utf16.«valid_utf8?/1».eq_1]
    rfl
  | cons b rest ih =>
    rw [Elixir.Pealist.Internal.Utf16.«valid_utf8?/1».eq_1]
    have hb : b.toNat < 128 := h b List.mem_cons_self
    have hend : Lynx.Term.Bitstring.matchEnd (bytesTerm (b :: rest).toArray) = false := by
      simp [bytesTerm, Lynx.Term.Bitstring.matchEnd, Lynx.Term.Bitstring.bitSize, ByteArray.size]
    simp only [hend, matchUtf8_ascii_cons b rest hb, Lynx.Term.Bitstring.extract_some,
      matchTail_all_bytes]
    exact ih (fun x hx => h x (List.mem_cons_of_mem b hx))

private theorem isMember_true_false_nil :
    Lynx.Term.isMember (.atom "true") [.atom "false", .atom "nil"] = .atom "false" := rfl

private theorem guard_atom_false {α : Type} (onTrue onFalse : Unit → Except Lynx.Exception α) :
    Lynx.Except.guard (.ok (.atom "false")) onTrue onFalse = onFalse () := rfl

private theorem except_bind_ok {α β : Type} {e : Except Lynx.Exception α} {v : α}
    {f : α → Except Lynx.Exception β} (he : e = .ok v) :
    Except.bind e f = f v := by
  subst he; rfl

private theorem valid_xml_char_ascii (b : UInt8) (hge : 32 ≤ b.toNat) (hlt : b.toNat < 128) :
    Elixir.Pealist.Xml.Encode.«valid_xml_char?/1» (.integer b.toNat) = .ok (.atom "true") := by
  have hge32 : Erlang.erlang.«>=/2» (.integer b.toNat) (.integer 32) = .ok (.atom "true") := by
    simp [show (32 : Int) ≤ (b.toNat : Int) by omega]
  have hle55295 : Erlang.erlang.«=</2» (.integer b.toNat) (.integer 55295) = .ok (.atom "true") := by
    simp [show (b.toNat : Int) ≤ 55295 by omega]
  have hnot9 : (b.toNat : Int) ≠ 9 := by omega
  have hnot10 : (b.toNat : Int) ≠ 10 := by omega
  have hnot13 : (b.toNat : Int) ≠ 13 := by omega
  have hmem : Lynx.Term.isMember (.integer b.toNat)
      [.integer 9, .integer 10, .integer 13] = .atom "false" := by
    simp [Lynx.Term.isMember_cons, Lynx.Term.isMember_nil, hnot9, hnot10, hnot13]
  have hand : Lynx.Except.andAlso (.ok (.atom "true")) (.ok (.atom "true")) = .ok (.atom "true") := rfl
  have hor_ft : Lynx.Except.orElse (.ok (.atom "false")) (.ok (.atom "true")) = .ok (.atom "true") := rfl
  have hor_t : ∀ e : Except Lynx.Exception Lynx.Term,
      Lynx.Except.orElse (.ok (.atom "true")) e = .ok (.atom "true") := fun _ => rfl
  simp only [Elixir.Pealist.Xml.Encode.«valid_xml_char?/1», hmem, hge32, hle55295, hand, hor_ft, hor_t]

private theorem escape_loop_ascii (bs : List UInt8) (orig : Lynx.Term) (acc : List Lynx.Term)
    (h : ∀ b ∈ bs, 32 ≤ b.toNat ∧ b.toNat < 128 ∧ b.toNat ≠ 38 ∧ b.toNat ≠ 60 ∧ b.toNat ≠ 62) :
    Elixir.Pealist.Xml.Encode.«escape_loop/3» (bytesTerm bs.toArray) orig (.list acc) =
      (do
        let rev ← Erlang.lists.«reverse/1» (.list ((bs.map fun b => bytesTerm #[b]).reverse ++ acc))
        let bin ← Erlang.erlang.«iolist_to_binary/1» rev
        pure (.tuple #[.atom "ok", bin])) := by
  induction bs generalizing acc with
  | nil =>
    rw [Elixir.Pealist.Xml.Encode.«escape_loop/3».eq_1]
    have hend : Lynx.Term.Bitstring.matchEnd (bytesTerm #[].toList.toArray) = true := rfl
    simp [hend]
  | cons b rest ih =>
    rw [Elixir.Pealist.Xml.Encode.«escape_loop/3».eq_1]
    obtain ⟨hge, hlt, hne38, hne60, hne62⟩ := h b List.mem_cons_self
    have hend : Lynx.Term.Bitstring.matchEnd (bytesTerm (b :: rest).toArray) = false :=
      Lynx.Term.Bitstring.matchEnd_byte b rest (Lynx.Term.Bitstring.valid_aligned _)
    have hvalid := valid_xml_char_ascii b hge hlt
    have hseg : Lynx.Term.Bitstring.utf8Segment (.integer b.toNat) = .ok (bytesTerm #[b]) :=
      Lynx.Term.Bitstring.utf8Segment_ascii b hlt
    have hnot13 : (b.toNat : Int) ≠ 13 := by omega
    have hnot38 : (b.toNat : Int) ≠ 38 := by omega
    have hnot60 : (b.toNat : Int) ≠ 60 := by omega
    have hnot62 : (b.toNat : Int) ≠ 62 := by omega
    simp only [hend, matchUtf8_ascii_cons b rest hlt, Lynx.Term.Bitstring.extract_some,
      matchTail_all_bytes, hvalid, bind, Except.bind, pure, Except.pure,
      isMember_true_false_nil, guard_atom_false]
    split
    · rename_i heq
      split at heq
      · rename_i h2; injection h2 with h2; exact absurd h2 hnot38
      · rename_i h2; injection h2 with h2; exact absurd h2 hnot60
      · rename_i h2; injection h2 with h2; exact absurd h2 hnot62
      · rename_i h2; injection h2 with h2; exact absurd h2 hnot13
      · rw [hseg] at heq; injection heq
    · rename_i v heq
      split at heq
      · rename_i h2; injection h2 with h2; exact absurd h2 hnot38
      · rename_i h2; injection h2 with h2; exact absurd h2 hnot60
      · rename_i h2; injection h2 with h2; exact absurd h2 hnot62
      · rename_i h2; injection h2 with h2; exact absurd h2 hnot13
      · rw [hseg] at heq; injection heq with hv; subst hv
        have hstep := ih (bytesTerm #[b] :: acc) (fun x hx => h x (List.mem_cons_of_mem b hx))
        have hlist : (List.map (fun b => bytesTerm #[b]) rest).reverse ++ (bytesTerm #[b] :: acc) =
            (List.map (fun b => bytesTerm #[b]) (b :: rest)).reverse ++ acc := by
          simp [List.append_assoc]
        rw [hlist] at hstep
        simpa only [bind, Except.bind, pure, Except.pure] using hstep

private theorem mapEntries_pair (k1 v1 k2 v2 : Lynx.Term)
    (hne : Lynx.Term.compareExact (Lynx.Term.fuel k1 k2) k1 k2 ≠ .eq)
    (hne21 : Lynx.Term.compareExact (Lynx.Term.fuel k2 k1) k2 k1 ≠ .eq) :
    Lynx.Term.mapEntries [(k1, v1), (k2, v2)] = [(k1, v1), (k2, v2)] ∨
    Lynx.Term.mapEntries [(k1, v1), (k2, v2)] = [(k2, v2), (k1, v1)] := by
  have h1 := Lynx.Term.mapLookup_mapEntries [(k1, v1), (k2, v2)] k1
  have h2 := Lynx.Term.mapLookup_mapEntries [(k1, v1), (k2, v2)] k2
  simp [Lynx.Term.mapLookup, Lynx.Term.equalExact_eq_decide, hne21] at h1 h2
  have hmem : ∀ e ∈ Lynx.Term.mapEntries [(k1, v1), (k2, v2)], e = (k1, v1) ∨ e = (k2, v2) := by
    intro e he
    simpa using Lynx.Term.mem_of_mem_mapEntries he
  have hdist := Lynx.Term.mapEntries_distinct [(k1, v1), (k2, v2)]
  match hm : Lynx.Term.mapEntries [(k1, v1), (k2, v2)], hmem, hdist, h1, h2 with
  | [], _, _, h1, _ => simp at h1
  | [a], hmem, _, h1, h2 =>
    rcases hmem a (by simp) with rfl | rfl
    · simp [hne21] at h2
    · simp [hne] at h1
  | [a, b], hmem, hdist, _, _ =>
    rcases hmem a (by simp) with rfl | rfl <;> rcases hmem b (by simp) with rfl | rfl
    · simp at hdist
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp at hdist
  | a :: b :: c :: _, hmem, hdist, _, _ =>
    rcases hmem a (by simp) with rfl | rfl <;>
      rcases hmem b (by simp) with rfl | rfl <;>
      rcases hmem c (by simp) with rfl | rfl <;>
      simp at hdist

private def defaultEncodeOpts : Lynx.Term :=
  .map [(.atom "__struct__", .atom "Elixir.Pealist.EncodeOptions"),
        (.atom "deduplicate", .atom "true"),
        (.atom "encode_uid_as_xml_dict", .atom "true"),
        (.atom "pretty", .atom "true"),
        (.atom "sort_dict_keys", .atom "false")]

private def tagStringOpen : Lynx.Term := bytesTerm #[60, 115, 116, 114, 105, 110, 103, 62]
private def tagStringClose : Lynx.Term := bytesTerm #[60, 47, 115, 116, 114, 105, 110, 103, 62]
private def tagIntOpen : Lynx.Term := bytesTerm #[60, 105, 110, 116, 101, 103, 101, 114, 62]
private def tagIntClose : Lynx.Term := bytesTerm #[60, 47, 105, 110, 116, 101, 103, 101, 114, 62]
private def tagKeyOpen : Lynx.Term := bytesTerm #[60, 107, 101, 121, 62]
private def tagKeyClose : Lynx.Term := bytesTerm #[60, 47, 107, 101, 121, 62]
private def tagDictOpen : Lynx.Term := bytesTerm #[60, 100, 105, 99, 116, 62]
private def tagDictClose : Lynx.Term := bytesTerm #[60, 47, 100, 105, 99, 116, 62]

private theorem write_value_string_d1 (funTable : Lynx.Term.FunTable) (k : Nat) (s : Lynx.Term)
    (bs : Array UInt8) (hs : s = bytesTerm bs)
    (hesc : Elixir.Pealist.Xml.Encode.«escape_xml_text/1» s = .ok (.tuple #[.atom "ok", s])) :
    Elixir.Pealist.Xml.Encode.«write_value/3» (Lynx.Dispatcher.ofTable funTable (k + 2))
      s defaultEncodeOpts (.integer 1) =
    .ok (.tuple #[.atom "ok", .list [bytesTerm #[9], tagStringOpen, s, tagStringClose, bytesTerm #[10]]]) := by
  subst hs
  rw [show k + 2 = (k + 1) + 1 from rfl, Lynx.Dispatcher.ofTable, Lynx.Dispatcher.step]
  rw [Elixir.Pealist.Xml.Encode.«write_value/3».eq_def]
  have hgk_p : Lynx.Term.getMapKeys [.atom "pretty"] defaultEncodeOpts = [.atom "true"] := rfl
  have hind : Elixir.Pealist.Xml.Encode.«indent/2» (.atom "true") (.integer 1) = .ok (bytesTerm #[9]) := rfl
  have hto : Elixir.Pealist.Encoder.«to_plist/1» (bytesTerm bs) = .ok (bytesTerm bs) := rfl
  simp only [hgk_p, hind, hto, isMember_true_false_nil, guard_atom_false,
    bind, Except.bind, pure, Except.pure]
  rw [Lynx.Dispatcher.ofTable, Lynx.Dispatcher.step]
  rw [Elixir.Pealist.Xml.Encode.«write_plist_value/5».eq_def]
  simp only [bytesTerm] at hesc ⊢
  simp only [hesc, bind, Except.bind, pure, Except.pure]
  rfl

private theorem write_value_int_d1 (funTable : Lynx.Term.FunTable) (k : Nat) :
    Elixir.Pealist.Xml.Encode.«write_value/3» (Lynx.Dispatcher.ofTable funTable (k + 2))
      (.integer 0) defaultEncodeOpts (.integer 1) =
    .ok (.tuple #[.atom "ok", .list [bytesTerm #[9], tagIntOpen, bytesTerm #[48], tagIntClose, bytesTerm #[10]]]) := by
  rw [show k + 2 = (k + 1) + 1 from rfl, Lynx.Dispatcher.ofTable, Lynx.Dispatcher.step]
  rw [Elixir.Pealist.Xml.Encode.«write_value/3».eq_def]
  have hgk_p : Lynx.Term.getMapKeys [.atom "pretty"] defaultEncodeOpts = [.atom "true"] := rfl
  have hind : Elixir.Pealist.Xml.Encode.«indent/2» (.atom "true") (.integer 1) = .ok (bytesTerm #[9]) := rfl
  have hto : Elixir.Pealist.Encoder.«to_plist/1» (.integer 0) = .ok (.integer 0) := rfl
  simp only [hgk_p, hind, hto, isMember_true_false_nil, guard_atom_false,
    bind, Except.bind, pure, Except.pure]
  rw [Lynx.Dispatcher.ofTable, Lynx.Dispatcher.step]
  rw [Elixir.Pealist.Xml.Encode.«write_plist_value/5».eq_def]
  simp only [bind, Except.bind, pure, Except.pure]
  rfl

private theorem write_dict_entry_step (funTable : Lynx.Term.FunTable) (k : Nat)
    (kbs : Array UInt8) (v rest acc valIo : Lynx.Term)
    (hesc : Elixir.Pealist.Xml.Encode.«escape_xml_text/1» (bytesTerm kbs) =
      .ok (.tuple #[.atom "ok", bytesTerm kbs]))
    (hval : Elixir.Pealist.Xml.Encode.«write_value/3» (Lynx.Dispatcher.ofTable funTable (k + 2))
      v defaultEncodeOpts (.integer 1) = .ok (.tuple #[.atom "ok", valIo])) :
    Elixir.Pealist.Xml.Encode.«write_dict_entries/4» (Lynx.Dispatcher.ofTable funTable (k + 3))
      (.cons (.tuple #[bytesTerm kbs, v]) rest) defaultEncodeOpts (.integer 1) acc =
    Elixir.Pealist.Xml.Encode.«write_dict_entries/4» (Lynx.Dispatcher.ofTable funTable (k + 2))
      rest defaultEncodeOpts (.integer 1)
      (.cons (.list [bytesTerm #[9], tagKeyOpen, bytesTerm kbs, tagKeyClose, bytesTerm #[10], valIo]) acc) := by
  rw [show k + 3 = (k + 2) + 1 from rfl, Lynx.Dispatcher.ofTable, Lynx.Dispatcher.step]
  rw [Elixir.Pealist.Xml.Encode.«write_dict_entries/4».eq_def]
  have hgk_p : Lynx.Term.getMapKeys [.atom "pretty"] defaultEncodeOpts = [.atom "true"] := rfl
  have hind1 : Elixir.Pealist.Xml.Encode.«indent/2» (.atom "true") (.integer 1) = .ok (bytesTerm #[9]) := rfl
  simp only [bytesTerm] at hesc ⊢
  simp only [hgk_p, hind1, hesc, hval, isMember_true_false_nil, guard_atom_false,
    bind, Except.bind, pure, Except.pure]
  rfl

set_option maxRecDepth 2000 in
private theorem result_encode_xml (funTable : Lynx.Term.FunTable) (k : Nat) :
    Elixir.Pealist.«encode_xml/1» (Lynx.Dispatcher.ofTable funTable (k + 8)) resultPayload =
      .ok (.tuple #[.atom "ok", bytesTerm (xmlHeaderBytes ++ xmlEntryMsgBytes ++ xmlEntryNumBytes ++ xmlFooterBytes).toArray]) ∨
    Elixir.Pealist.«encode_xml/1» (Lynx.Dispatcher.ofTable funTable (k + 8)) resultPayload =
      .ok (.tuple #[.atom "ok", bytesTerm (xmlHeaderBytes ++ xmlEntryNumBytes ++ xmlEntryMsgBytes ++ xmlFooterBytes).toArray]) := by
  have he1 : Elixir.Pealist.Xml.Encode.«escape_xml_text/1» (bytesTerm kMsgBytes.toArray) =
      .ok (.tuple #[.atom "ok", bytesTerm kMsgBytes.toArray]) := by
    simp only [Elixir.Pealist.Xml.Encode.«escape_xml_text/1», kMsgBytes]
    change Elixir.Pealist.Xml.Encode.«escape_loop/3» (bytesTerm kMsgBytes.toArray) _ (.list []) = _
    rw [escape_loop_ascii kMsgBytes _ [] (by decide)]; rfl
  have he2 : Elixir.Pealist.Xml.Encode.«escape_xml_text/1» (bytesTerm vResBytes.toArray) =
      .ok (.tuple #[.atom "ok", bytesTerm vResBytes.toArray]) := by
    simp only [Elixir.Pealist.Xml.Encode.«escape_xml_text/1», vResBytes]
    change Elixir.Pealist.Xml.Encode.«escape_loop/3» (bytesTerm vResBytes.toArray) _ (.list []) = _
    rw [escape_loop_ascii vResBytes _ [] (by decide)]; rfl
  have he3 : Elixir.Pealist.Xml.Encode.«escape_xml_text/1» (bytesTerm kNumBytes.toArray) =
      .ok (.tuple #[.atom "ok", bytesTerm kNumBytes.toArray]) := by
    simp only [Elixir.Pealist.Xml.Encode.«escape_xml_text/1», kNumBytes]
    change Elixir.Pealist.Xml.Encode.«escape_loop/3» (bytesTerm kNumBytes.toArray) _ (.list []) = _
    rw [escape_loop_ascii kNumBytes _ [] (by decide)]; rfl
  let entry1Io : Lynx.Term :=
    .list [bytesTerm #[9], tagKeyOpen, bytesTerm kMsgBytes.toArray, tagKeyClose, bytesTerm #[10],
      .list [bytesTerm #[9], tagStringOpen, bytesTerm vResBytes.toArray, tagStringClose, bytesTerm #[10]]]
  let entry2Io : Lynx.Term :=
    .list [bytesTerm #[9], tagKeyOpen, bytesTerm kNumBytes.toArray, tagKeyClose, bytesTerm #[10],
      .list [bytesTerm #[9], tagIntOpen, bytesTerm #[48], tagIntClose, bytesTerm #[10]]]
  have hpairs := mapEntries_pair
    (bytesTerm kMsgBytes.toArray) (bytesTerm vResBytes.toArray)
    (bytesTerm kNumBytes.toArray) (.integer 0) (by decide) (by decide)
  have hgk_s : Lynx.Term.getMapKeys [.atom "__struct__"] defaultEncodeOpts =
      [.atom "Elixir.Pealist.EncodeOptions"] := rfl
  have hgk_p : Lynx.Term.getMapKeys [.atom "pretty"] defaultEncodeOpts = [.atom "true"] := rfl
  have hgk_sk : Lynx.Term.getMapKeys [.atom "sort_dict_keys"] defaultEncodeOpts = [.atom "false"] := rfl
  have hgk_res_s : Lynx.Term.getMapKeys [.atom "__struct__"] resultPayload = [] := rfl
  have hind0 : Elixir.Pealist.Xml.Encode.«indent/2» (.atom "true") (.integer 0) = .ok (bytesTerm #[]) := rfl
  have hto : Elixir.Pealist.Encoder.«to_plist/1» resultPayload = .ok resultPayload := rfl
  have hadd : Erlang.erlang.«+/2» (.integer 0) (.integer 1) = .ok (.integer 1) := rfl
  have hcommon : ∀ e1 e2 entries_io,
      Erlang.maps.«to_list/1» resultPayload = .ok (.cons e1 (.cons e2 .nil)) →
      Elixir.Pealist.Xml.Encode.«write_dict_entries/4» (Lynx.Dispatcher.ofTable funTable (k + 5))
        (.cons e1 (.cons e2 .nil)) defaultEncodeOpts (.integer 1) .nil = .ok (.tuple #[.atom "ok", entries_io]) →
      Elixir.Pealist.«encode_xml/1» (Lynx.Dispatcher.ofTable funTable (k + 8)) resultPayload =
        (do
          let bin ← Erlang.erlang.«iolist_to_binary/1»
            (.list [Elixir.Pealist.Xml.Encode.lynx_literal_zwn6k3xc,
              .list [bytesTerm #[], tagDictOpen, bytesTerm #[10], entries_io,
                     bytesTerm #[], tagDictClose, bytesTerm #[10]],
              bytesTerm #[60, 47, 112, 108, 105, 115, 116, 62, 10]])
          pure (.tuple #[.atom "ok", bin])) := by
    intro e1 e2 entries_io hto_list hwe
    simp only [Elixir.Pealist.«encode_xml/1», Elixir.Pealist.«encode_xml/2»,
      Elixir.Pealist.«to_encode_options/1»]
    change Elixir.Pealist.Xml.Encode.«encode/2» (Lynx.Dispatcher.ofTable funTable (k + 8))
      resultPayload defaultEncodeOpts = _
    rw [Elixir.Pealist.Xml.Encode.«encode/2».eq_def]
    simp only [hgk_s, hgk_p, isMember_true_false_nil, guard_atom_false,
      bind, Except.bind, pure, Except.pure]
    rw [show k + 8 = (k + 7) + 1 from rfl, Lynx.Dispatcher.ofTable, Lynx.Dispatcher.step]
    rw [Elixir.Pealist.Xml.Encode.«write_value/3».eq_def]
    simp only [hgk_p, hind0, hto, isMember_true_false_nil, guard_atom_false,
      bind, Except.bind, pure, Except.pure]
    rw [show k + 7 = (k + 6) + 1 from rfl, Lynx.Dispatcher.ofTable, Lynx.Dispatcher.step]
    rw [Elixir.Pealist.Xml.Encode.«write_plist_value/5».eq_def]
    have hte : Elixir.Pealist.Dict.«to_entries/2» (Lynx.Dispatcher.ofTable funTable (k + 6))
        resultPayload (.atom "false") = .ok (.cons e1 (.cons e2 .nil)) := by
      simp only [Elixir.Pealist.Dict.«to_entries/2», resultPayload] at hto_list ⊢
      rw [hto_list]
      rfl
    simp only [resultPayload] at hgk_res_s hte ⊢
    simp only [hgk_res_s, hgk_sk, hte, bind, Except.bind, pure, Except.pure]
    rw [show k + 6 = (k + 5) + 1 from rfl, Lynx.Dispatcher.ofTable, Lynx.Dispatcher.step]
    rw [Elixir.Pealist.Xml.Encode.«write_nonempty_dict/5».eq_def]
    simp only [hadd, hwe, bind, Except.bind, pure, Except.pure]
    rfl
  rcases hpairs with hp | hp
  · left
    have hto_list : Erlang.maps.«to_list/1» resultPayload =
        .ok (.cons (.tuple #[bytesTerm kMsgBytes.toArray, bytesTerm vResBytes.toArray])
          (.cons (.tuple #[bytesTerm kNumBytes.toArray, .integer 0]) .nil)) := by
      simp [Erlang.maps.«to_list/1», resultPayload, hp]
    have hwe : Elixir.Pealist.Xml.Encode.«write_dict_entries/4» (Lynx.Dispatcher.ofTable funTable (k + 5))
        (.cons (.tuple #[bytesTerm kMsgBytes.toArray, bytesTerm vResBytes.toArray])
          (.cons (.tuple #[bytesTerm kNumBytes.toArray, .integer 0]) .nil))
        defaultEncodeOpts (.integer 1) .nil = .ok (.tuple #[.atom "ok", .list [entry1Io, entry2Io]]) := by
      rw [show k + 5 = (k + 2) + 3 from rfl,
        write_dict_entry_step funTable (k + 2) _ _ _ _ _ he1 (write_value_string_d1 funTable (k + 2) _ _ rfl he2)]
      rw [show (k + 2) + 2 = (k + 1) + 3 from rfl,
        write_dict_entry_step funTable (k + 1) _ _ _ _ _ he3 (write_value_int_d1 funTable (k + 1))]
      rw [show (k + 1) + 2 = (k + 2) + 1 from rfl, Lynx.Dispatcher.ofTable, Lynx.Dispatcher.step,
        Elixir.Pealist.Xml.Encode.«write_dict_entries/4».eq_def]
      rfl
    rw [hcommon _ _ _ hto_list hwe]
    rfl
  · right
    have hto_list : Erlang.maps.«to_list/1» resultPayload =
        .ok (.cons (.tuple #[bytesTerm kNumBytes.toArray, .integer 0])
          (.cons (.tuple #[bytesTerm kMsgBytes.toArray, bytesTerm vResBytes.toArray]) .nil)) := by
      simp [Erlang.maps.«to_list/1», resultPayload, hp]
    have hwe : Elixir.Pealist.Xml.Encode.«write_dict_entries/4» (Lynx.Dispatcher.ofTable funTable (k + 5))
        (.cons (.tuple #[bytesTerm kNumBytes.toArray, .integer 0])
          (.cons (.tuple #[bytesTerm kMsgBytes.toArray, bytesTerm vResBytes.toArray]) .nil))
        defaultEncodeOpts (.integer 1) .nil = .ok (.tuple #[.atom "ok", .list [entry2Io, entry1Io]]) := by
      rw [show k + 5 = (k + 2) + 3 from rfl,
        write_dict_entry_step funTable (k + 2) _ _ _ _ _ he3 (write_value_int_d1 funTable (k + 2))]
      rw [show (k + 2) + 2 = (k + 1) + 3 from rfl,
        write_dict_entry_step funTable (k + 1) _ _ _ _ _ he1 (write_value_string_d1 funTable (k + 1) _ _ rfl he2)]
      rw [show (k + 1) + 2 = (k + 2) + 1 from rfl, Lynx.Dispatcher.ofTable, Lynx.Dispatcher.step,
        Elixir.Pealist.Xml.Encode.«write_dict_entries/4».eq_def]
      rfl
    rw [hcommon _ _ _ hto_list hwe]
    rfl

private theorem matchBinary_prefix (a b : List UInt8) :
    Lynx.Term.Bitstring.matchBinary (bytesTerm (a ++ b).toArray) (.integer a.length) 8 =
      some (bytesTerm a.toArray, bytesTerm b.toArray) := by
  have happ := Lynx.Term.Bitstring.append_bytes a b
  have hbits := Lynx.Term.Bitstring.append_bits
    (Lynx.Term.Bitstring.toBits ⟨a.toArray⟩ 0) (Lynx.Term.Bitstring.toBits ⟨b.toArray⟩ 0)
  rw [Lynx.Term.Bitstring.ofBits_toBits_aligned, Lynx.Term.Bitstring.ofBits_toBits_aligned] at hbits
  rw [happ] at hbits
  injection hbits with hof
  have hto : Lynx.Term.Bitstring.toBits ⟨(a ++ b).toArray⟩ 0 =
      Lynx.Term.Bitstring.toBits ⟨a.toArray⟩ 0 ++ Lynx.Term.Bitstring.toBits ⟨b.toArray⟩ 0 := by
    have h1 := congrArg (fun t => match t with
      | .bitstring ba lb _ => Lynx.Term.Bitstring.toBits ba lb
      | _ => []) hof
    exact h1.trans (Lynx.Term.Bitstring.ofBits_toBits _)
  rw [Lynx.Term.Bitstring.matchBinary_eq_bitwise]
  simp only [bytesTerm, hto]
  have hlen : (Lynx.Term.Bitstring.toBits ⟨a.toArray⟩ 0).length = a.length * 8 := by
    rw [Lynx.Term.Bitstring.toBits_length_aligned]; simp [ByteArray.size]
  have hle : a.length * 8 ≤ (Lynx.Term.Bitstring.toBits ⟨a.toArray⟩ 0 ++
      Lynx.Term.Bitstring.toBits ⟨b.toArray⟩ 0).length := by
    rw [List.length_append, hlen]; omega
  simp only [Int.natCast_nonneg, Int.toNat_natCast, hle,
    List.take_append_of_le_length (Nat.le_of_eq hlen.symm),
    List.take_of_length_le (Nat.le_of_eq hlen),
    List.drop_append_of_le_length (Nat.le_of_eq hlen.symm),
    List.drop_of_length_le (Nat.le_of_eq hlen), List.nil_append,
    Lynx.Term.Bitstring.ofBits_toBits_aligned]
  simp

private theorem slice_bytes_mid (pre mid suf : List UInt8) :
    Elixir.Pealist.Xml.Lexer.«slice_bytes/3» (bytesTerm (pre ++ mid ++ suf).toArray)
      (.integer pre.length) (.integer mid.length) = .ok (bytesTerm mid.toArray) := by
  rw [Elixir.Pealist.Xml.Lexer.«slice_bytes/3», List.append_assoc,
    matchBinary_prefix pre (mid ++ suf)]
  simp only [Lynx.Term.Bitstring.extract_some, matchBinary_prefix mid suf, matchTail_all_bytes]
  rfl

private theorem matchInteger_8 (b : UInt8) (rest : List UInt8) :
    Lynx.Term.Bitstring.matchInteger (bytesTerm (b :: rest).toArray) (.integer 8) 1 Bool.false Bool.false =
      some (.integer b.toNat, bytesTerm rest.toArray) :=
  Lynx.Term.Bitstring.matchInteger_byte b rest (Lynx.Term.Bitstring.valid_aligned _)

private theorem matchInteger_16 (b1 b2 : UInt8) (rest : List UInt8) :
    Lynx.Term.Bitstring.matchInteger (bytesTerm (b1 :: b2 :: rest).toArray) (.integer 16) 1 Bool.false Bool.false =
      some (.integer ((b1.toNat * 256 + b2.toNat : Nat) : Int), bytesTerm rest.toArray) := by
  simpa [List.foldl, bytesTerm] using
    Lynx.Term.Bitstring.matchInteger_bytes [b1, b2] rest (Lynx.Term.Bitstring.valid_aligned _) 16 rfl

private theorem matchInteger_24 (b1 b2 b3 : UInt8) (rest : List UInt8) :
    Lynx.Term.Bitstring.matchInteger (bytesTerm (b1 :: b2 :: b3 :: rest).toArray) (.integer 24) 1 Bool.false Bool.false =
      some (.integer (((b1.toNat * 256 + b2.toNat) * 256 + b3.toNat : Nat) : Int), bytesTerm rest.toArray) := by
  simpa [List.foldl, bytesTerm] using
    Lynx.Term.Bitstring.matchInteger_bytes [b1, b2, b3] rest (Lynx.Term.Bitstring.valid_aligned _) 24 rfl

private theorem matchInteger_64 (b1 b2 b3 b4 b5 b6 b7 b8 : UInt8) (rest : List UInt8) :
    Lynx.Term.Bitstring.matchInteger (bytesTerm (b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: rest).toArray)
      (.integer 64) 1 Bool.false Bool.false =
      some (.integer ((((((((b1.toNat * 256 + b2.toNat) * 256 + b3.toNat) * 256 + b4.toNat) * 256 + b5.toNat) * 256 + b6.toNat) * 256 + b7.toNat) * 256 + b8.toNat : Nat) : Int),
        bytesTerm rest.toArray) := by
  simpa [List.foldl, bytesTerm] using
    Lynx.Term.Bitstring.matchInteger_bytes [b1, b2, b3, b4, b5, b6, b7, b8] rest
      (Lynx.Term.Bitstring.valid_aligned _) 64 rfl

private theorem matchEnd_cons (b : UInt8) (rest : List UInt8) :
    Lynx.Term.Bitstring.matchEnd (bytesTerm (b :: rest).toArray) = false :=
  Lynx.Term.Bitstring.matchEnd_byte b rest (Lynx.Term.Bitstring.valid_aligned _)

private theorem add_nat_1 (pos : Nat) :
    Erlang.erlang.«+/2» (.integer pos) (.integer 1) = .ok (.integer ((pos + 1 : Nat) : Int)) := by
  simp [Int.natCast_add]

private theorem add_nat_2 (pos : Nat) :
    Erlang.erlang.«+/2» (.integer pos) (.integer 2) = .ok (.integer ((pos + 2 : Nat) : Int)) := by
  simp [Int.natCast_add]

private theorem guard_atom_true {α : Type} (onT onF : Unit → Except Lynx.Exception α) :
    Lynx.Except.guard (.ok (.atom "true")) onT onF = onT () := rfl

private theorem longest_pair (c1 c2 : UInt8) (bytes : List UInt8) (limit : Nat) :
    Lynx.Binary.longest [[c1, c2]] bytes limit =
      if 2 ≤ limit ∧ [c1, c2].isPrefixOf bytes then some 2 else none := by
  simp [Lynx.Binary.longest]

private theorem find_pair_first (c1 c2 : UInt8) (low high : Nat) (tail : List UInt8) :
    ∀ (before : List UInt8) (offset : Nat), (∀ b ∈ before, b ≠ c1) → low ≤ offset →
      offset + before.length + 2 ≤ high →
      Lynx.Binary.find [[c1, c2]] low high (before ++ c1 :: c2 :: tail) offset =
        some (offset + before.length, 2)
  | [], offset, _, lower, below => by
    simp only [List.length_nil, Nat.add_zero] at below
    have hnot_ge : ¬ high ≤ offset := by omega
    have hnot_lt : ¬ offset < low := by omega
    have head : Lynx.Binary.longest [[c1, c2]] (c1 :: c2 :: tail) (high - offset) = some 2 := by
      simp [longest_pair, List.isPrefixOf]
      omega
    rw [List.nil_append, Lynx.Binary.find, ite_eq_right hnot_ge, ite_eq_right hnot_lt, head]
    rfl
  | b :: rest, offset, absent, lower, below => by
    have hb : b ≠ c1 := absent b List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ≠ c1 := fun x hx => absent x (List.mem_cons_of_mem b hx)
    simp only [List.length_cons] at below
    have hnot_ge : ¬ high ≤ offset := by omega
    have hnot_lt : ¬ offset < low := by omega
    have ih := find_pair_first c1 c2 low high tail rest (offset + 1) hrest (by omega) (by omega)
    have head : Lynx.Binary.longest [[c1, c2]] (b :: (rest ++ c1 :: c2 :: tail)) (high - offset) = none := by
      simp [longest_pair, List.isPrefixOf, Ne.symm hb]
    rw [List.cons_append, Lynx.Binary.find, ite_eq_right hnot_ge, ite_eq_right hnot_lt, head, ih]
    simp only [List.length_cons]
    congr 2
    omega

private theorem match_pair_first (c1 c2 : UInt8) (before after : List UInt8)
    (valid_pat : Lynx.Term.Bitstring.Valid ⟨#[c1, c2]⟩ 0)
    (hbefore : ∀ b ∈ before, b ≠ c1) :
    Erlang.binary.«match/2» (bytesTerm (before ++ c1 :: c2 :: after).toArray)
      (.bitstring ⟨#[c1, c2]⟩ 0 valid_pat) =
      .ok (.tuple #[.integer before.length, .integer 2]) := by
  have hfirst := find_pair_first c1 c2 0 (before ++ c1 :: c2 :: after).length after before 0
    hbefore (Nat.zero_le _) (by simp)
  simp only [Erlang.binary.«match/2», Erlang.binary.«match/3», bytesTerm,
    Lynx.Binary.bytes?, Lynx.Binary.patterns?, Lynx.Term.properList?, Lynx.Binary.matchScope?]
  change (match Lynx.Binary.find [[c1, c2]] 0 (before ++ c1 :: c2 :: after).length
      (before ++ c1 :: c2 :: after) 0 with
    | some (position, length) => Except.ok (Lynx.Term.tuple #[Lynx.Term.integer position, Lynx.Term.integer length])
    | none => Except.ok (Lynx.Term.atom "nomatch")) = _
  rw [hfirst]
  simp

private theorem skip_pi_run (pre tail : List UInt8) (orig : Lynx.Term) (pos : Nat) (pi_start acc : Lynx.Term)
    (hpre : ∀ b ∈ pre, b.toNat ≠ 63) :
    Elixir.Pealist.Xml.Lexer.«skip_pi/5» (bytesTerm (pre ++ 63 :: 62 :: tail).toArray) orig
      (.integer pos) pi_start acc =
    Elixir.Pealist.Xml.Lexer.«lex/4» (bytesTerm tail.toArray) orig (.integer ((pos + pre.length + 2 : Nat) : Int)) acc := by
  rw [Elixir.Pealist.Xml.Lexer.«skip_pi/5».eq_1]
  have hne63 : ∀ b ∈ pre, b ≠ (63 : UInt8) := fun b hb heq => hpre b hb (by subst heq; rfl)
  have hmatch := match_pair_first 63 62 pre tail (Lynx.Term.Bitstring.valid_aligned _) hne63
  have hadd_pos : Erlang.erlang.«+/2» (.integer pos) (.integer pre.length) =
      .ok (.integer ((pos + pre.length : Nat) : Int)) := by
    simp [Int.natCast_add]
  have h16190 : (((63 : UInt8).toNat * 256 + (62 : UInt8).toNat : Nat) : Int) = 16190 := rfl
  simp only [hmatch, bind, Except.bind, matchBinary_prefix pre (63 :: 62 :: tail),
    Lynx.Term.Bitstring.extract_some, matchInteger_16, h16190, matchTail_all_bytes,
    hadd_pos, add_nat_2]

private theorem skip_doctype_unquoted (pre tail : List UInt8) (orig : Lynx.Term) (pos : Nat)
    (dstart acc : Lynx.Term)
    (hpre : ∀ b ∈ pre, b.toNat ≠ 34 ∧ b.toNat ≠ 39 ∧ b.toNat ≠ 91 ∧ b.toNat ≠ 93 ∧ b.toNat ≠ 62) :
    Elixir.Pealist.Xml.Lexer.«skip_doctype/7» (bytesTerm (pre ++ tail).toArray) orig
      (.integer pos) (.integer 0) (.atom "nil") dstart acc =
    Elixir.Pealist.Xml.Lexer.«skip_doctype/7» (bytesTerm tail.toArray) orig
      (.integer ((pos + pre.length : Nat) : Int)) (.integer 0) (.atom "nil") dstart acc := by
  induction pre generalizing pos with
  | nil => simp
  | cons b rest ih =>
    rw [Elixir.Pealist.Xml.Lexer.«skip_doctype/7».eq_1]
    obtain ⟨h34, h39, h91, h93, h62⟩ := hpre b List.mem_cons_self
    have hnil : Erlang.erlang.«/=/2» (.atom "nil") (.atom "nil") = .ok (.atom "false") := rfl
    have hmem : Lynx.Term.isMember (.integer b.toNat) [.integer 34, .integer 39] = .atom "false" := by
      simp [Lynx.Term.isMember_cons, Lynx.Term.isMember_nil,
        show (b.toNat : Int) ≠ 34 by omega, show (b.toNat : Int) ≠ 39 by omega]
    have h91i : (b.toNat : Int) ≠ 91 := by omega
    have h93i : (b.toNat : Int) ≠ 93 := by omega
    have h62i : (b.toNat : Int) ≠ 62 := by omega
    simp only [List.cons_append, matchEnd_cons, matchInteger_8, Lynx.Term.Bitstring.extract_some,
      matchTail_all_bytes, hnil, guard_atom_false, hmem]
    split
    · rename_i heq; injection heq with heq; exact absurd heq h91i
    · rename_i heq; injection heq with heq; exact absurd heq h93i
    · split
      · rename_i heq; injection heq with heq; exact absurd heq h62i
      · simp only [bind, Except.bind, add_nat_1]
        rw [ih (pos + 1) (fun x hx => hpre x (List.mem_cons_of_mem b hx))]
        congr 1; simp only [List.length_cons]; congr 1; omega

private theorem skip_doctype_quoted_loop (pre tail : List UInt8) (orig : Lynx.Term) (p : Nat)
    (dstart acc : Lynx.Term) (hpre : ∀ b ∈ pre, b.toNat ≠ 34) :
    Elixir.Pealist.Xml.Lexer.«skip_doctype/7» (bytesTerm (pre ++ 34 :: tail).toArray) orig
      (.integer p) (.integer 0) (.integer 34) dstart acc =
    Elixir.Pealist.Xml.Lexer.«skip_doctype/7» (bytesTerm tail.toArray) orig
      (.integer ((p + pre.length + 1 : Nat) : Int)) (.integer 0) (.atom "nil") dstart acc := by
  induction pre generalizing p with
  | nil =>
    rw [Elixir.Pealist.Xml.Lexer.«skip_doctype/7».eq_1]
    have hne : Erlang.erlang.«/=/2» (.integer 34) (.atom "nil") = .ok (.atom "true") := rfl
    have heq : Erlang.erlang.«==/2» (.integer ((34 : UInt8).toNat : Int)) (.integer 34) = .ok (.atom "true") := rfl
    simp only [List.nil_append, matchEnd_cons, matchInteger_8, Lynx.Term.Bitstring.extract_some,
      matchTail_all_bytes, hne, guard_atom_true, heq, bind, Except.bind, add_nat_1,
      List.length_nil, Nat.add_zero]
  | cons b rest ih =>
    rw [Elixir.Pealist.Xml.Lexer.«skip_doctype/7».eq_1]
    have hb : b.toNat ≠ 34 := hpre b List.mem_cons_self
    have hne : Erlang.erlang.«/=/2» (.integer 34) (.atom "nil") = .ok (.atom "true") := rfl
    have hneq : Erlang.erlang.«==/2» (.integer b.toNat) (.integer 34) = .ok (.atom "false") := by
      simp [Erlang.erlang.«==/2», show (b.toNat : Int) ≠ 34 by omega]
    simp only [List.cons_append, matchEnd_cons, matchInteger_8, Lynx.Term.Bitstring.extract_some,
      matchTail_all_bytes, hne, guard_atom_true, hneq, bind, Except.bind, add_nat_1]
    rw [ih (p + 1) (fun x hx => hpre x (List.mem_cons_of_mem b hx))]
    congr 1; simp only [List.length_cons]; congr 1; omega

private theorem skip_doctype_quoted (pre tail : List UInt8) (orig : Lynx.Term) (pos : Nat)
    (dstart acc : Lynx.Term) (hpre : ∀ b ∈ pre, b.toNat ≠ 34) :
    Elixir.Pealist.Xml.Lexer.«skip_doctype/7» (bytesTerm (34 :: pre ++ 34 :: tail).toArray) orig
      (.integer pos) (.integer 0) (.atom "nil") dstart acc =
    Elixir.Pealist.Xml.Lexer.«skip_doctype/7» (bytesTerm tail.toArray) orig
      (.integer ((pos + pre.length + 2 : Nat) : Int)) (.integer 0) (.atom "nil") dstart acc := by
  have henter : Elixir.Pealist.Xml.Lexer.«skip_doctype/7» (bytesTerm (34 :: (pre ++ 34 :: tail)).toArray) orig
      (.integer pos) (.integer 0) (.atom "nil") dstart acc =
      Elixir.Pealist.Xml.Lexer.«skip_doctype/7» (bytesTerm (pre ++ 34 :: tail).toArray) orig
      (.integer ((pos + 1 : Nat) : Int)) (.integer 0) (.integer 34) dstart acc := by
    rw [Elixir.Pealist.Xml.Lexer.«skip_doctype/7».eq_1]
    have hnil : Erlang.erlang.«/=/2» (.atom "nil") (.atom "nil") = .ok (.atom "false") := rfl
    have h34 : ((34 : UInt8).toNat : Int) = 34 := rfl
    have hmem : Lynx.Term.isMember (.integer 34) [.integer 34, .integer 39] = .atom "true" := rfl
    simp only [matchEnd_cons, matchInteger_8, Lynx.Term.Bitstring.extract_some,
      matchTail_all_bytes, hnil, guard_atom_false, h34, hmem, guard_atom_true,
      bind, Except.bind, add_nat_1]
  simp only [List.cons_append] at henter ⊢
  rw [henter, skip_doctype_quoted_loop pre tail orig (pos + 1) dstart acc hpre]
  congr 1; congr 1; omega

private theorem read_text_run (pre tail : List UInt8) (orig : Lynx.Term) (pos : Nat) (tstart acc : Lynx.Term)
    (hpre : ∀ b ∈ pre, b.toNat ≠ 60 ∧ b.toNat ≠ 38 ∧ b.toNat ≠ 13) :
    Elixir.Pealist.Xml.Lexer.«read_text/5» (bytesTerm (pre ++ tail).toArray) orig
      (.integer pos) tstart acc =
    Elixir.Pealist.Xml.Lexer.«read_text/5» (bytesTerm tail.toArray) orig
      (.integer ((pos + pre.length : Nat) : Int)) tstart acc := by
  induction pre generalizing pos with
  | nil => simp
  | cons b rest ih =>
    rw [Elixir.Pealist.Xml.Lexer.«read_text/5».eq_1]
    obtain ⟨h60, h38, h13⟩ := hpre b List.mem_cons_self
    have h60i : (b.toNat : Int) ≠ 60 := by omega
    have h38i : (b.toNat : Int) ≠ 38 := by omega
    have h13i : (b.toNat : Int) ≠ 13 := by omega
    simp only [List.cons_append, matchEnd_cons, matchInteger_8, Lynx.Term.Bitstring.extract_some,
      matchTail_all_bytes]
    split
    · rename_i heq; injection heq with heq; exact absurd heq h60i
    · split
      · rename_i heq; injection heq with heq; exact absurd heq h38i
      · split
        · rename_i heq; injection heq with heq; exact absurd heq h13i
        · split
          · rename_i heq; injection heq with heq; exact absurd heq h13i
          · simp only [bind, Except.bind, add_nat_1]
            rw [ih (pos + 1) (fun x hx => hpre x (List.mem_cons_of_mem b hx))]
            congr 1; simp only [List.length_cons]; congr 1; omega

private theorem cmp_ge_true {a b : Int} (h : b ≤ a) : (compare a b).isGE = true := by
  have hnotlt : ¬ (a < b) := by omega
  simp only [Ordering.isGE, compare, compareOfLessAndEq, hnotlt, ↓reduceIte]
  by_cases heq : a = b <;> simp [heq]

private theorem cmp_le_true {a b : Int} (h : a ≤ b) : (compare a b).isLE = true := by
  by_cases hlt : a < b
  · simp [Ordering.isLE, compare, compareOfLessAndEq, hlt]
  · have heq : a = b := by omega
    simp [Ordering.isLE, compare, compareOfLessAndEq, heq]

private theorem cmp_le_false {a b : Int} (h : b < a) : (compare a b).isLE = false := by
  have hnotlt : ¬ (a < b) := by omega
  have hneq : a ≠ b := by omega
  simp [Ordering.isLE, compare, compareOfLessAndEq, hnotlt, hneq]

private theorem is_name_byte_lower (b : UInt8) (h1 : 97 ≤ b.toNat) (h2 : b.toNat ≤ 122) :
    (Lynx.Except.tryWith
      (do
        let _29 ←
          Lynx.Except.orElse
            (Lynx.Except.andAlso
              (Erlang.erlang.«>=/2» (.integer b.toNat) (.integer 65))
              (Erlang.erlang.«=</2» (.integer b.toNat) (.integer 90)))
            (Lynx.Except.orElse
              (Lynx.Except.andAlso
                (Erlang.erlang.«>=/2» (.integer b.toNat) (.integer 97))
                (Erlang.erlang.«=</2» (.integer b.toNat) (.integer 122)))
              (Lynx.Except.orElse
                (Lynx.Except.andAlso
                  (Erlang.erlang.«>=/2» (.integer b.toNat) (.integer 48))
                  (Erlang.erlang.«=</2» (.integer b.toNat) (.integer 57)))
                (Lynx.Except.orElse
                  (Except.ok
                    (Lynx.Term.isMember (.integer b.toNat)
                      [.integer 95, .integer 58, .integer 45, .integer 46]))
                  (Erlang.erlang.«>=/2» (.integer b.toNat) (.integer 128)))))
        Erlang.erlang.«=:=/2» _29 (.atom "true"))
      (fun vTry => pure vTry)
      (fun lynxException =>
        have _ := Lynx.Exception.classTerm lynxException
        have _ := Lynx.Exception.reason lynxException
        pure (.atom "false"))) = .ok (.atom "true") := by
  have hge65 : (compare (b.toNat : Int) 65).isGE = true := cmp_ge_true (by omega)
  have hle90 : (compare (b.toNat : Int) 90).isLE = false := cmp_le_false (by omega)
  have hge97 : (compare (b.toNat : Int) 97).isGE = true := cmp_ge_true (by omega)
  have hle122 : (compare (b.toNat : Int) 122).isLE = true := cmp_le_true (by omega)
  simp [Lynx.Except.orElse, Lynx.Except.andAlso,
    Erlang.erlang.«>=/2», Erlang.erlang.«=</2», Erlang.erlang.«=:=/2»,
    hge65, hle90, hge97, hle122]

private theorem scan_open_tag_name_run (pre tail : List UInt8) (orig : Lynx.Term)
    (pos : Nat) (nstart tstart acc : Lynx.Term)
    (hpre : ∀ b ∈ pre, 97 ≤ b.toNat ∧ b.toNat ≤ 122) :
    Elixir.Pealist.Xml.Lexer.«scan_open_tag_name/6» (bytesTerm (pre ++ tail).toArray) orig
      (.integer pos) nstart tstart acc =
    Elixir.Pealist.Xml.Lexer.«scan_open_tag_name/6» (bytesTerm tail.toArray) orig
      (.integer ((pos + pre.length : Nat) : Int)) nstart tstart acc := by
  induction pre generalizing pos with
  | nil => simp
  | cons b rest ih =>
    rw [Elixir.Pealist.Xml.Lexer.«scan_open_tag_name/6».eq_1]
    obtain ⟨h1, h2⟩ := hpre b List.mem_cons_self
    simp only [List.cons_append, matchInteger_8, Lynx.Term.Bitstring.extract_some,
      matchTail_all_bytes]
    rw [is_name_byte_lower b h1 h2, guard_atom_true]
    simp only [bind, Except.bind, add_nat_1]
    rw [ih (pos + 1) (fun x hx => hpre x (List.mem_cons_of_mem b hx))]
    congr 1; simp only [List.length_cons]; congr 1; omega

private theorem scan_close_tag_name_run (pre tail : List UInt8) (orig : Lynx.Term)
    (pos : Nat) (nstart tstart acc : Lynx.Term)
    (hpre : ∀ b ∈ pre, 97 ≤ b.toNat ∧ b.toNat ≤ 122) :
    Elixir.Pealist.Xml.Lexer.«scan_close_tag_name/6» (bytesTerm (pre ++ tail).toArray) orig
      (.integer pos) nstart tstart acc =
    Elixir.Pealist.Xml.Lexer.«scan_close_tag_name/6» (bytesTerm tail.toArray) orig
      (.integer ((pos + pre.length : Nat) : Int)) nstart tstart acc := by
  induction pre generalizing pos with
  | nil => simp
  | cons b rest ih =>
    rw [Elixir.Pealist.Xml.Lexer.«scan_close_tag_name/6».eq_1]
    obtain ⟨h1, h2⟩ := hpre b List.mem_cons_self
    simp only [List.cons_append, matchInteger_8, Lynx.Term.Bitstring.extract_some,
      matchTail_all_bytes]
    rw [is_name_byte_lower b h1 h2, guard_atom_true]
    simp only [bind, Except.bind, add_nat_1]
    rw [ih (pos + 1) (fun x hx => hpre x (List.mem_cons_of_mem b hx))]
    congr 1; simp only [List.length_cons]; congr 1; omega

private theorem read_tag_rest_unquoted (pre tail : List UInt8) (orig : Lynx.Term) (pos : Nat)
    (name tstart acc : Lynx.Term)
    (hpre : ∀ b ∈ pre, b.toNat ≠ 34 ∧ b.toNat ≠ 39 ∧ b.toNat ≠ 47 ∧ b.toNat ≠ 62 ∧ b.toNat ≠ 60) :
    Elixir.Pealist.Xml.Lexer.«read_tag_rest/7» (bytesTerm (pre ++ tail).toArray) orig
      (.integer pos) (.atom "nil") name tstart acc =
    Elixir.Pealist.Xml.Lexer.«read_tag_rest/7» (bytesTerm tail.toArray) orig
      (.integer ((pos + pre.length : Nat) : Int)) (.atom "nil") name tstart acc := by
  induction pre generalizing pos with
  | nil => simp
  | cons b rest ih =>
    rw [Elixir.Pealist.Xml.Lexer.«read_tag_rest/7».eq_1]
    obtain ⟨h34, h39, h47, h62, h60⟩ := hpre b List.mem_cons_self
    have hnil : Erlang.erlang.«/=/2» (.atom "nil") (.atom "nil") = .ok (.atom "false") := rfl
    have hmem : Lynx.Term.isMember (.integer b.toNat) [.integer 34, .integer 39] = .atom "false" := by
      simp [Lynx.Term.isMember_cons, Lynx.Term.isMember_nil,
        show (b.toNat : Int) ≠ 34 by omega, show (b.toNat : Int) ≠ 39 by omega]
    have h47i : (b.toNat : Int) ≠ 47 := by omega
    have h62i : (b.toNat : Int) ≠ 62 := by omega
    have h60i : (b.toNat : Int) ≠ 60 := by omega
    simp only [List.cons_append, matchEnd_cons, matchInteger_8, Lynx.Term.Bitstring.extract_some,
      matchTail_all_bytes, hnil, guard_atom_false, hmem]
    split
    · rename_i heq; injection heq with heq; exact absurd heq h47i
    · split
      · rename_i heq; injection heq with heq; exact absurd heq h47i
      · split
        · rename_i heq; injection heq with heq; exact absurd heq h62i
        · split
          · rename_i heq; injection heq with heq; exact absurd heq h60i
          · simp only [bind, Except.bind, add_nat_1]
            rw [ih (pos + 1) (fun x hx => hpre x (List.mem_cons_of_mem b hx))]
            congr 1; simp only [List.length_cons]; congr 1; omega

private theorem read_tag_rest_quoted_loop (pre tail : List UInt8) (orig : Lynx.Term) (p : Nat)
    (name tstart acc : Lynx.Term) (hpre : ∀ b ∈ pre, b.toNat ≠ 34) :
    Elixir.Pealist.Xml.Lexer.«read_tag_rest/7» (bytesTerm (pre ++ 34 :: tail).toArray) orig
      (.integer p) (.integer 34) name tstart acc =
    Elixir.Pealist.Xml.Lexer.«read_tag_rest/7» (bytesTerm tail.toArray) orig
      (.integer ((p + pre.length + 1 : Nat) : Int)) (.atom "nil") name tstart acc := by
  induction pre generalizing p with
  | nil =>
    rw [Elixir.Pealist.Xml.Lexer.«read_tag_rest/7».eq_1]
    have hne : Erlang.erlang.«/=/2» (.integer 34) (.atom "nil") = .ok (.atom "true") := rfl
    have heq : Erlang.erlang.«==/2» (.integer ((34 : UInt8).toNat : Int)) (.integer 34) = .ok (.atom "true") := rfl
    simp only [List.nil_append, matchEnd_cons, matchInteger_8, Lynx.Term.Bitstring.extract_some,
      matchTail_all_bytes, hne, guard_atom_true, heq, bind, Except.bind, add_nat_1,
      List.length_nil, Nat.add_zero]
  | cons b rest ih =>
    rw [Elixir.Pealist.Xml.Lexer.«read_tag_rest/7».eq_1]
    have hb : b.toNat ≠ 34 := hpre b List.mem_cons_self
    have hne : Erlang.erlang.«/=/2» (.integer 34) (.atom "nil") = .ok (.atom "true") := rfl
    have hneq : Erlang.erlang.«==/2» (.integer b.toNat) (.integer 34) = .ok (.atom "false") := by
      simp [Erlang.erlang.«==/2», show (b.toNat : Int) ≠ 34 by omega]
    simp only [List.cons_append, matchEnd_cons, matchInteger_8, Lynx.Term.Bitstring.extract_some,
      matchTail_all_bytes, hne, guard_atom_true, hneq, bind, Except.bind, add_nat_1]
    rw [ih (p + 1) (fun x hx => hpre x (List.mem_cons_of_mem b hx))]
    congr 1; simp only [List.length_cons]; congr 1; omega

private theorem read_tag_rest_quoted (pre tail : List UInt8) (orig : Lynx.Term) (pos : Nat)
    (name tstart acc : Lynx.Term) (hpre : ∀ b ∈ pre, b.toNat ≠ 34) :
    Elixir.Pealist.Xml.Lexer.«read_tag_rest/7» (bytesTerm (34 :: pre ++ 34 :: tail).toArray) orig
      (.integer pos) (.atom "nil") name tstart acc =
    Elixir.Pealist.Xml.Lexer.«read_tag_rest/7» (bytesTerm tail.toArray) orig
      (.integer ((pos + pre.length + 2 : Nat) : Int)) (.atom "nil") name tstart acc := by
  have henter : Elixir.Pealist.Xml.Lexer.«read_tag_rest/7» (bytesTerm (34 :: (pre ++ 34 :: tail)).toArray) orig
      (.integer pos) (.atom "nil") name tstart acc =
      Elixir.Pealist.Xml.Lexer.«read_tag_rest/7» (bytesTerm (pre ++ 34 :: tail).toArray) orig
      (.integer ((pos + 1 : Nat) : Int)) (.integer 34) name tstart acc := by
    rw [Elixir.Pealist.Xml.Lexer.«read_tag_rest/7».eq_1]
    have hnil : Erlang.erlang.«/=/2» (.atom "nil") (.atom "nil") = .ok (.atom "false") := rfl
    have h34 : ((34 : UInt8).toNat : Int) = 34 := rfl
    have hmem : Lynx.Term.isMember (.integer 34) [.integer 34, .integer 39] = .atom "true" := rfl
    simp only [matchEnd_cons, matchInteger_8, Lynx.Term.Bitstring.extract_some,
      matchTail_all_bytes, hnil, guard_atom_false, h34, hmem, guard_atom_true,
      bind, Except.bind, add_nat_1]
  simp only [List.cons_append] at henter ⊢
  rw [henter, read_tag_rest_quoted_loop pre tail orig (pos + 1) name tstart acc hpre]
  congr 1; congr 1; omega

private theorem sub_nat_add (a b : Nat) :
    Erlang.erlang.«-/2» (.integer ((a + b : Nat) : Int)) (.integer a) = .ok (.integer b) := by
  simp [Int.natCast_add]; omega

private theorem lex_plain_text (seen : List UInt8) (c : UInt8) (rest after : List UInt8) (acc : Lynx.Term)
    (hascii : ∀ b ∈ c :: rest, b.toNat < 128 ∧ b.toNat ≠ 60 ∧ b.toNat ≠ 38 ∧ b.toNat ≠ 13) :
    Elixir.Pealist.Xml.Lexer.«lex/4» (bytesTerm ((c :: rest) ++ 60 :: after).toArray)
      (bytesTerm (seen ++ (c :: rest) ++ 60 :: after).toArray) (.integer seen.length) acc =
    Elixir.Pealist.Xml.Lexer.«lex_markup/4» (bytesTerm after.toArray)
      (bytesTerm (seen ++ (c :: rest) ++ 60 :: after).toArray) (.integer ((seen.length + (c :: rest).length : Nat) : Int))
      (.cons (.tuple #[.atom "text", bytesTerm (c :: rest).toArray, .integer seen.length]) acc) := by
  obtain ⟨_, hc60, hc38, hc13⟩ := hascii c List.mem_cons_self
  have h60i : (c.toNat : Int) ≠ 60 := by omega
  have h38i : (c.toNat : Int) ≠ 38 := by omega
  have h13i : (c.toNat : Int) ≠ 13 := by omega
  rw [Elixir.Pealist.Xml.Lexer.«lex/4».eq_1]
  simp only [List.cons_append, matchEnd_cons, matchInteger_8, Lynx.Term.Bitstring.extract_some,
    matchTail_all_bytes]
  split
  · rename_i heq; injection heq with heq; exact absurd heq h60i
  · split
    · rename_i heq; injection heq with heq; exact absurd heq h38i
    · split
      · rename_i heq; injection heq with heq; exact absurd heq h13i
      · split
        · rename_i heq; injection heq with heq; exact absurd heq h13i
        · simp only [bind, Except.bind, add_nat_1]
          rw [read_text_run rest (60 :: after) _ (seen.length + 1) _ _
            (fun x hx => let ⟨_, a, b, d⟩ := hascii x (List.mem_cons_of_mem c hx); ⟨a, b, d⟩)]
          rw [Elixir.Pealist.Xml.Lexer.«read_text/5».eq_1]
          have h60eq : ((60 : UInt8).toNat : Int) = 60 := rfl
          simp only [matchEnd_cons, matchInteger_8, Lynx.Term.Bitstring.extract_some,
            matchTail_all_bytes, h60eq]
          have hpos_eq : seen.length + 1 + rest.length = seen.length + (c :: rest).length := by
            simp only [List.length_cons]; omega
          rw [hpos_eq]
          simp only [bind, Except.bind, sub_nat_add]
          rw [slice_bytes_mid seen (c :: rest) (60 :: after)]
          simp only [valid_utf8_ascii (c :: rest) (fun x hx => (hascii x hx).1),
            isMember_true_false_nil, guard_atom_false]

private theorem lex_trailing_text (seen : List UInt8) (c : UInt8) (rest : List UInt8) (acc : Lynx.Term)
    (hascii : ∀ b ∈ c :: rest, b.toNat < 128 ∧ b.toNat ≠ 60 ∧ b.toNat ≠ 38 ∧ b.toNat ≠ 13) :
    Elixir.Pealist.Xml.Lexer.«lex/4» (bytesTerm (c :: rest).toArray)
      (bytesTerm (seen ++ (c :: rest)).toArray) (.integer seen.length) acc =
    (do
      let rev ← Erlang.lists.«reverse/1»
        (.cons (.tuple #[.atom "text", bytesTerm (c :: rest).toArray, .integer seen.length]) acc)
      pure (.tuple #[.atom "ok", rev])) := by
  obtain ⟨_, hc60, hc38, hc13⟩ := hascii c List.mem_cons_self
  have h60i : (c.toNat : Int) ≠ 60 := by omega
  have h38i : (c.toNat : Int) ≠ 38 := by omega
  have h13i : (c.toNat : Int) ≠ 13 := by omega
  rw [Elixir.Pealist.Xml.Lexer.«lex/4».eq_1]
  simp only [matchEnd_cons, matchInteger_8, Lynx.Term.Bitstring.extract_some, matchTail_all_bytes]
  split
  · rename_i heq; injection heq with heq; exact absurd heq h60i
  · split
    · rename_i heq; injection heq with heq; exact absurd heq h38i
    · split
      · rename_i heq; injection heq with heq; exact absurd heq h13i
      · split
        · rename_i heq; injection heq with heq; exact absurd heq h13i
        · simp only [bind, Except.bind, add_nat_1]
          have hrun := read_text_run rest [] (bytesTerm (seen ++ c :: rest).toArray)
            (seen.length + 1) (.integer seen.length) acc
            (fun x hx => let ⟨_, a, b, d⟩ := hascii x (List.mem_cons_of_mem c hx); ⟨a, b, d⟩)
          simp only [List.append_nil] at hrun
          rw [hrun, Elixir.Pealist.Xml.Lexer.«read_text/5».eq_1]
          have hend : Lynx.Term.Bitstring.matchEnd (bytesTerm ([] : List UInt8).toArray) = true := rfl
          have hpos_eq : seen.length + 1 + rest.length = seen.length + (c :: rest).length := by
            simp only [List.length_cons]; omega
          rw [hend, hpos_eq]
          simp only [bind, Except.bind, sub_nat_add]
          have hslice := slice_bytes_mid seen (c :: rest) []
          simp only [List.append_nil] at hslice
          rw [hslice]
          simp only [valid_utf8_ascii (c :: rest) (fun x hx => (hascii x hx).1),
            isMember_true_false_nil, guard_atom_false]

private theorem is_name_byte_62 :
    (Lynx.Except.tryWith
      (do
        let _29 ←
          Lynx.Except.orElse
            (Lynx.Except.andAlso
              (Erlang.erlang.«>=/2» (.integer ((62 : UInt8).toNat : Int)) (.integer 65))
              (Erlang.erlang.«=</2» (.integer ((62 : UInt8).toNat : Int)) (.integer 90)))
            (Lynx.Except.orElse
              (Lynx.Except.andAlso
                (Erlang.erlang.«>=/2» (.integer ((62 : UInt8).toNat : Int)) (.integer 97))
                (Erlang.erlang.«=</2» (.integer ((62 : UInt8).toNat : Int)) (.integer 122)))
              (Lynx.Except.orElse
                (Lynx.Except.andAlso
                  (Erlang.erlang.«>=/2» (.integer ((62 : UInt8).toNat : Int)) (.integer 48))
                  (Erlang.erlang.«=</2» (.integer ((62 : UInt8).toNat : Int)) (.integer 57)))
                (Lynx.Except.orElse
                  (Except.ok
                    (Lynx.Term.isMember (.integer ((62 : UInt8).toNat : Int))
                      [.integer 95, .integer 58, .integer 45, .integer 46]))
                  (Erlang.erlang.«>=/2» (.integer ((62 : UInt8).toNat : Int)) (.integer 128)))))
        Erlang.erlang.«=:=/2» _29 (.atom "true"))
      (fun vTry => pure vTry)
      (fun lynxException =>
        have _ := Lynx.Exception.classTerm lynxException
        have _ := Lynx.Exception.reason lynxException
        pure (.atom "false"))) = .ok (.atom "false") := rfl

private theorem lex_markup_open_tag (seen : List UInt8) (c1 c2 c3 : UInt8) (nrest after : List UInt8) (acc : Lynx.Term)
    (hname : ∀ b ∈ c1 :: c2 :: c3 :: nrest, 97 ≤ b.toNat ∧ b.toNat ≤ 122) :
    Elixir.Pealist.Xml.Lexer.«lex_markup/4» (bytesTerm ((c1 :: c2 :: c3 :: nrest) ++ 62 :: after).toArray)
      (bytesTerm (seen ++ 60 :: (c1 :: c2 :: c3 :: nrest) ++ 62 :: after).toArray)
      (.integer seen.length) acc =
    Elixir.Pealist.Xml.Lexer.«lex/4» (bytesTerm after.toArray)
      (bytesTerm (seen ++ 60 :: (c1 :: c2 :: c3 :: nrest) ++ 62 :: after).toArray)
      (.integer ((seen.length + (c1 :: c2 :: c3 :: nrest).length + 2 : Nat) : Int))
      (.cons (.tuple #[.atom "open_tag", bytesTerm (c1 :: c2 :: c3 :: nrest).toArray, .atom "false", .integer seen.length]) acc) := by
  let name := c1 :: c2 :: c3 :: nrest
  obtain ⟨hc1a, _⟩ := hname c1 List.mem_cons_self
  have h24 : Lynx.Term.Bitstring.matchInteger (bytesTerm (name ++ 62 :: after).toArray)
      (.integer 24) 1 Bool.false Bool.false =
      some (.integer (((c1.toNat * 256 + c2.toNat) * 256 + c3.toNat : Nat) : Int),
        bytesTerm (nrest ++ 62 :: after).toArray) := by
    simpa [name, List.foldl, bytesTerm] using
      Lynx.Term.Bitstring.matchInteger_bytes [c1, c2, c3] (nrest ++ 62 :: after)
        (Lynx.Term.Bitstring.valid_aligned _) 24 rfl
  have hne24 : (((c1.toNat * 256 + c2.toNat) * 256 + c3.toNat : Nat) : Int) ≠ 2174253 := by
    have := c2.toNat_lt; have := c3.toNat_lt; omega
  have hne63 : (c1.toNat : Int) ≠ 63 := by omega
  have hne47 : (c1.toNat : Int) ≠ 47 := by omega
  have hne33 : (c1.toNat : Int) ≠ 33 := by omega
  have hm8 : Lynx.Term.Bitstring.matchInteger (bytesTerm (name ++ 62 :: after).toArray)
      (.integer 8) 1 Bool.false Bool.false =
      some (.integer c1.toNat, bytesTerm (c2 :: c3 :: nrest ++ 62 :: after).toArray) :=
    matchInteger_8 c1 (c2 :: c3 :: nrest ++ 62 :: after)
  -- Check 64-bit matches fail because first byte is c1 ≥ 97 (whereas '!' is 33)
  have hm64_ne : ∀ (v : Lynx.Term) (r : Lynx.Term),
      Lynx.Term.Bitstring.matchInteger (bytesTerm (name ++ 62 :: after).toArray)
        (.integer 64) 1 Bool.false Bool.false = some (v, r) →
      v ≠ .integer 2403588786565169499 ∧
      v ≠ .integer 2397128052264489029 ∧
      v ≠ .integer 2406170573869248613 := by
    intro v r hm64
    cases hrest5 : nrest ++ 62 :: after with
    | nil =>
      have : (nrest ++ 62 :: after).length = 0 := by rw [hrest5]; rfl
      simp at this
    | cons d1 r1 =>
      cases r1 with
      | nil =>
        have hlt64 : (Lynx.Term.Bitstring.toBits ⟨(name ++ 62 :: after).toArray⟩ 0).length < 64 := by
          rw [Lynx.Term.Bitstring.toBits_length_aligned]
          simp [name, ByteArray.size, hrest5]
        simp [bytesTerm, Lynx.Term.Bitstring.matchInteger, show ¬ (64 ≤ (Lynx.Term.Bitstring.toBits ⟨(name ++ 62 :: after).toArray⟩ 0).length) by omega] at hm64
      | cons d2 r2 =>
        cases r2 with
        | nil =>
          have hlt64 : (Lynx.Term.Bitstring.toBits ⟨(name ++ 62 :: after).toArray⟩ 0).length < 64 := by
            rw [Lynx.Term.Bitstring.toBits_length_aligned]
            simp [name, ByteArray.size, hrest5]
          simp [bytesTerm, Lynx.Term.Bitstring.matchInteger, show ¬ (64 ≤ (Lynx.Term.Bitstring.toBits ⟨(name ++ 62 :: after).toArray⟩ 0).length) by omega] at hm64
        | cons d3 r3 =>
          cases r3 with
          | nil =>
            have hlt64 : (Lynx.Term.Bitstring.toBits ⟨(name ++ 62 :: after).toArray⟩ 0).length < 64 := by
              rw [Lynx.Term.Bitstring.toBits_length_aligned]
              simp [name, ByteArray.size, hrest5]
            simp [bytesTerm, Lynx.Term.Bitstring.matchInteger, show ¬ (64 ≤ (Lynx.Term.Bitstring.toBits ⟨(name ++ 62 :: after).toArray⟩ 0).length) by omega] at hm64
          | cons d4 r4 =>
            cases r4 with
            | nil =>
              have hlt64 : (Lynx.Term.Bitstring.toBits ⟨(name ++ 62 :: after).toArray⟩ 0).length < 64 := by
                rw [Lynx.Term.Bitstring.toBits_length_aligned]
                simp [name, ByteArray.size, hrest5]
              simp [bytesTerm, Lynx.Term.Bitstring.matchInteger, show ¬ (64 ≤ (Lynx.Term.Bitstring.toBits ⟨(name ++ 62 :: after).toArray⟩ 0).length) by omega] at hm64
            | cons d5 r5 =>
              have h64 := Lynx.Term.Bitstring.matchInteger_bytes [c1, c2, c3, d1, d2, d3, d4, d5] r5
                (Lynx.Term.Bitstring.valid_aligned _) 64 rfl
              have hlist_eq : name ++ 62 :: after = [c1, c2, c3, d1, d2, d3, d4, d5] ++ r5 := by
                simp [name, hrest5]
              simp only [bytesTerm] at hm64
              rw [hlist_eq, h64] at hm64
              injection hm64 with hp; injection hp with hv _
              subst hv
              have := c2.toNat_lt; have := c3.toNat_lt; have := d1.toNat_lt; have := d2.toNat_lt
              have := d3.toNat_lt; have := d4.toNat_lt; have := d5.toNat_lt
              refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> injection heq with heq <;> simp [List.foldl] at heq <;> omega
  have hlex_step :
      Elixir.Pealist.Xml.Lexer.«lex_markup/4» (bytesTerm (name ++ 62 :: after).toArray)
        (bytesTerm (seen ++ 60 :: name ++ 62 :: after).toArray) (.integer seen.length) acc =
      Elixir.Pealist.Xml.Lexer.«scan_open_tag_name/6» (bytesTerm (name ++ 62 :: after).toArray)
        (bytesTerm (seen ++ 60 :: name ++ 62 :: after).toArray)
        (.integer ((seen.length + 1 : Nat) : Int)) (.integer ((seen.length + 1 : Nat) : Int))
        (.integer seen.length) acc := by
    rw [Elixir.Pealist.Xml.Lexer.«lex_markup/4».eq_1, h24]
    simp only [Lynx.Term.Bitstring.extract_some]
    split
    · rename_i heq; injection heq with heq; exact absurd heq hne24
    · cases hm64 : Lynx.Term.Bitstring.matchInteger (bytesTerm ((c1 :: c2 :: c3 :: nrest) ++ 62 :: after).toArray)
          (.integer 64) 1 Bool.false Bool.false with
      | none =>
        simp only [Lynx.Term.Bitstring.extract_none, hm8, Lynx.Term.Bitstring.extract_some, matchTail_all_bytes]
        split
        · rename_i heq; injection heq with heq; exact absurd heq hne63
        · split
          · rename_i heq; injection heq with heq; exact absurd heq hne47
          · simp only [bind, Except.bind, add_nat_1]
      | some vr =>
        rcases vr with ⟨v, r⟩
        obtain ⟨hn1, hn2, hn3⟩ := hm64_ne v r hm64
        simp only [Lynx.Term.Bitstring.extract_some, hm8, matchTail_all_bytes]
        split
        · rename_i heq; injection heq with heq; exact absurd heq hne63
        · split
          · rename_i heq; injection heq with heq; exact absurd heq hne47
          · simp only [bind, Except.bind, add_nat_1]
  rw [hlex_step]
  rw [scan_open_tag_name_run name (62 :: after) _ (seen.length + 1) _ _ _ hname]
  rw [Elixir.Pealist.Xml.Lexer.«scan_open_tag_name/6».eq_1]
  simp only [matchInteger_8, Lynx.Term.Bitstring.extract_some, matchTail_all_bytes]
  rw [is_name_byte_62, guard_atom_false]
  have hneq_pos : Erlang.erlang.«==/2» (.integer ((seen.length + 1 + name.length : Nat) : Int))
      (.integer ((seen.length + 1 : Nat) : Int)) = .ok (.atom "false") := by
    simp [Erlang.erlang.«==/2», Int.natCast_add]; simp [name]; omega
  simp only [bind, Except.bind, hneq_pos, sub_nat_add]
  have hslice_eq : seen ++ 60 :: name ++ 62 :: after = (seen ++ [60]) ++ name ++ (62 :: after) := by
    simp [List.append_assoc]
  have hlen1 : (seen ++ [60]).length = seen.length + 1 := by simp
  rw [hslice_eq, ← hlen1, slice_bytes_mid (seen ++ [60]) name (62 :: after)]
  simp only [valid_utf8_ascii name (fun x hx => by have := (hname x hx).2; omega),
    isMember_true_false_nil, guard_atom_false]
  rw [Elixir.Pealist.Xml.Lexer.«read_tag_rest/7».eq_1]
  have hnil : Erlang.erlang.«/=/2» (.atom "nil") (.atom "nil") = .ok (.atom "false") := rfl
  have hmem62 : Lynx.Term.isMember (.integer 62) [.integer 34, .integer 39] = .atom "false" := rfl
  have h62eq : ((62 : UInt8).toNat : Int) = 62 := rfl
  simp only [matchEnd_cons, matchInteger_8, Lynx.Term.Bitstring.extract_some, matchTail_all_bytes,
    hnil, guard_atom_false, h62eq, hmem62, bind, Except.bind, add_nat_1, hlen1, ← hslice_eq]
  have hpos_f : seen.length + 1 + name.length + 1 = seen.length + name.length + 2 := by omega
  rw [hpos_f]

private theorem lex_markup_close_tag (seen : List UInt8) (c1 c2 c3 : UInt8) (nrest after : List UInt8) (acc : Lynx.Term)
    (hname : ∀ b ∈ c1 :: c2 :: c3 :: nrest, 97 ≤ b.toNat ∧ b.toNat ≤ 122) :
    Elixir.Pealist.Xml.Lexer.«lex_markup/4» (bytesTerm (47 :: (c1 :: c2 :: c3 :: nrest) ++ 62 :: after).toArray)
      (bytesTerm (seen ++ 60 :: 47 :: (c1 :: c2 :: c3 :: nrest) ++ 62 :: after).toArray)
      (.integer seen.length) acc =
    Elixir.Pealist.Xml.Lexer.«lex/4» (bytesTerm after.toArray)
      (bytesTerm (seen ++ 60 :: 47 :: (c1 :: c2 :: c3 :: nrest) ++ 62 :: after).toArray)
      (.integer ((seen.length + (c1 :: c2 :: c3 :: nrest).length + 3 : Nat) : Int))
      (.cons (.tuple #[.atom "close_tag", bytesTerm (c1 :: c2 :: c3 :: nrest).toArray, .integer seen.length]) acc) := by
  let name := c1 :: c2 :: c3 :: nrest
  have h24 : Lynx.Term.Bitstring.matchInteger (bytesTerm (47 :: name ++ 62 :: after).toArray)
      (.integer 24) 1 Bool.false Bool.false =
      some (.integer (((47 * 256 + c1.toNat) * 256 + c2.toNat : Nat) : Int),
        bytesTerm (c3 :: nrest ++ 62 :: after).toArray) := by
    simpa [name, List.foldl, bytesTerm] using
      Lynx.Term.Bitstring.matchInteger_bytes [47, c1, c2] (c3 :: nrest ++ 62 :: after)
        (Lynx.Term.Bitstring.valid_aligned _) 24 rfl
  have hne24 : (((47 * 256 + c1.toNat) * 256 + c2.toNat : Nat) : Int) ≠ 2174253 := by
    have := c1.toNat_lt; have := c2.toNat_lt; omega
  have hm64_ne : ∀ (v : Lynx.Term) (r : Lynx.Term),
      Lynx.Term.Bitstring.matchInteger (bytesTerm (47 :: name ++ 62 :: after).toArray)
        (.integer 64) 1 Bool.false Bool.false = some (v, r) →
      v ≠ .integer 2403588786565169499 ∧
      v ≠ .integer 2397128052264489029 ∧
      v ≠ .integer 2406170573869248613 := by
    intro v r hm64
    cases hrest4 : nrest ++ 62 :: after with
    | nil =>
      have hlen0 : (nrest ++ 62 :: after).length = 0 := by rw [hrest4]; rfl
      simp at hlen0
    | cons d1 r1 =>
      cases r1 with
      | nil =>
        have hlt64 : (Lynx.Term.Bitstring.toBits ⟨(47 :: name ++ 62 :: after).toArray⟩ 0).length < 64 := by
          rw [Lynx.Term.Bitstring.toBits_length_aligned]; simp [name, ByteArray.size, hrest4]
        simp [bytesTerm, Lynx.Term.Bitstring.matchInteger] at hm64
        simp only [List.cons_append] at hlt64
        omega
      | cons d2 r2 =>
        cases r2 with
        | nil =>
          have hlt64 : (Lynx.Term.Bitstring.toBits ⟨(47 :: name ++ 62 :: after).toArray⟩ 0).length < 64 := by
            rw [Lynx.Term.Bitstring.toBits_length_aligned]; simp [name, ByteArray.size, hrest4]
          simp [bytesTerm, Lynx.Term.Bitstring.matchInteger] at hm64
          simp only [List.cons_append] at hlt64
          omega
        | cons d3 r3 =>
          cases r3 with
          | nil =>
            have hlt64 : (Lynx.Term.Bitstring.toBits ⟨(47 :: name ++ 62 :: after).toArray⟩ 0).length < 64 := by
              rw [Lynx.Term.Bitstring.toBits_length_aligned]; simp [name, ByteArray.size, hrest4]
            simp [bytesTerm, Lynx.Term.Bitstring.matchInteger] at hm64
            simp only [List.cons_append] at hlt64
            omega
          | cons d4 r4 =>
            have h64 := Lynx.Term.Bitstring.matchInteger_bytes [47, c1, c2, c3, d1, d2, d3, d4] r4
              (Lynx.Term.Bitstring.valid_aligned _) 64 rfl
            have hlist_eq : 47 :: name ++ 62 :: after = [47, c1, c2, c3, d1, d2, d3, d4] ++ r4 := by
              simp [name, hrest4]
            simp only [bytesTerm] at hm64
            rw [hlist_eq, h64] at hm64
            injection hm64 with hp; injection hp with hv _; subst hv
            have := c1.toNat_lt; have := c2.toNat_lt; have := c3.toNat_lt
            have := d1.toNat_lt; have := d2.toNat_lt; have := d3.toNat_lt; have := d4.toNat_lt
            refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> injection heq with heq <;> simp [List.foldl] at heq <;> omega
  have hlex_step :
      Elixir.Pealist.Xml.Lexer.«lex_markup/4» (bytesTerm (47 :: name ++ 62 :: after).toArray)
        (bytesTerm (seen ++ 60 :: 47 :: name ++ 62 :: after).toArray) (.integer seen.length) acc =
      Elixir.Pealist.Xml.Lexer.«scan_close_tag_name/6» (bytesTerm (name ++ 62 :: after).toArray)
        (bytesTerm (seen ++ 60 :: 47 :: name ++ 62 :: after).toArray)
        (.integer ((seen.length + 2 : Nat) : Int)) (.integer ((seen.length + 2 : Nat) : Int))
        (.integer seen.length) acc := by
    rw [Elixir.Pealist.Xml.Lexer.«lex_markup/4».eq_1, h24]
    have hm8 : Lynx.Term.Bitstring.matchInteger (bytesTerm (47 :: name ++ 62 :: after).toArray)
        (.integer 8) 1 Bool.false Bool.false =
        some (.integer 47, bytesTerm (name ++ 62 :: after).toArray) :=
      matchInteger_8 47 (name ++ 62 :: after)
    simp only [Lynx.Term.Bitstring.extract_some]
    split
    · rename_i heq; injection heq with heq; exact absurd heq hne24
    · cases hm64 : Lynx.Term.Bitstring.matchInteger (bytesTerm (47 :: (c1 :: c2 :: c3 :: nrest) ++ 62 :: after).toArray)
          (.integer 64) 1 Bool.false Bool.false with
      | none =>
        simp only [Lynx.Term.Bitstring.extract_none, hm8, Lynx.Term.Bitstring.extract_some,
          matchTail_all_bytes, bind, Except.bind, add_nat_2]
      | some vr =>
        rcases vr with ⟨v, r⟩
        obtain ⟨hn1, hn2, hn3⟩ := hm64_ne v r hm64
        simp only [Lynx.Term.Bitstring.extract_some, hm8, matchTail_all_bytes,
          bind, Except.bind, add_nat_2]
  rw [hlex_step, scan_close_tag_name_run name (62 :: after) _ (seen.length + 2) _ _ _ hname]
  rw [Elixir.Pealist.Xml.Lexer.«scan_close_tag_name/6».eq_1]
  simp only [matchInteger_8, Lynx.Term.Bitstring.extract_some, matchTail_all_bytes]
  rw [is_name_byte_62, guard_atom_false]
  have hneq_pos : Erlang.erlang.«==/2» (.integer ((seen.length + 2 + name.length : Nat) : Int))
      (.integer ((seen.length + 2 : Nat) : Int)) = .ok (.atom "false") := by
    simp [Erlang.erlang.«==/2», Int.natCast_add]; simp [name]; omega
  simp only [bind, Except.bind, hneq_pos, sub_nat_add]
  have hslice_eq : seen ++ 60 :: 47 :: name ++ 62 :: after = (seen ++ [60, 47]) ++ name ++ (62 :: after) := by
    simp [List.append_assoc]
  have hlen2 : (seen ++ [60, 47]).length = seen.length + 2 := by simp
  rw [hslice_eq, ← hlen2, slice_bytes_mid (seen ++ [60, 47]) name (62 :: after)]
  simp only [valid_utf8_ascii name (fun x hx => by have := (hname x hx).2; omega),
    isMember_true_false_nil, guard_atom_false]
  rw [Elixir.Pealist.Xml.Lexer.«skip_close_tag_ws/6».eq_1]
  have hws62 : Lynx.Term.isMember (.integer 62)
      [.integer 32, .integer 9, .integer 10, .integer 13] = .atom "false" := rfl
  have h62eq : ((62 : UInt8).toNat : Int) = 62 := rfl
  simp only [matchInteger_8, Lynx.Term.Bitstring.extract_some, matchTail_all_bytes,
    h62eq, hws62, guard_atom_false, bind, Except.bind, add_nat_1, hlen2, ← hslice_eq]
  have hpos_f : seen.length + 2 + name.length + 1 = seen.length + name.length + 3 := by omega
  rw [hpos_f]

private theorem is_name_byte_32 :
    (Lynx.Except.tryWith
      (do
        let _29 ←
          Lynx.Except.orElse
            (Lynx.Except.andAlso
              (Erlang.erlang.«>=/2» (.integer ((32 : UInt8).toNat : Int)) (.integer 65))
              (Erlang.erlang.«=</2» (.integer ((32 : UInt8).toNat : Int)) (.integer 90)))
            (Lynx.Except.orElse
              (Lynx.Except.andAlso
                (Erlang.erlang.«>=/2» (.integer ((32 : UInt8).toNat : Int)) (.integer 97))
                (Erlang.erlang.«=</2» (.integer ((32 : UInt8).toNat : Int)) (.integer 122)))
              (Lynx.Except.orElse
                (Lynx.Except.andAlso
                  (Erlang.erlang.«>=/2» (.integer ((32 : UInt8).toNat : Int)) (.integer 48))
                  (Erlang.erlang.«=</2» (.integer ((32 : UInt8).toNat : Int)) (.integer 57)))
                (Lynx.Except.orElse
                  (Except.ok
                    (Lynx.Term.isMember (.integer ((32 : UInt8).toNat : Int))
                      [.integer 95, .integer 58, .integer 45, .integer 46]))
                  (Erlang.erlang.«>=/2» (.integer ((32 : UInt8).toNat : Int)) (.integer 128)))))
        Erlang.erlang.«=:=/2» _29 (.atom "true"))
      (fun vTry => pure vTry)
      (fun lynxException =>
        have _ := Lynx.Exception.classTerm lynxException
        have _ := Lynx.Exception.reason lynxException
        pure (.atom "false"))) = .ok (.atom "false") := rfl

private def hdrPiBody : List UInt8 := [120, 109, 108, 32, 118, 101, 114, 115, 105, 111, 110, 61, 34, 49, 46, 48, 34, 32, 101, 110, 99, 111, 100, 105, 110, 103, 61, 34, 85, 84, 70, 45, 56, 34]
private def hdrDtPre1 : List UInt8 := [32, 112, 108, 105, 115, 116, 32, 80, 85, 66, 76, 73, 67, 32]
private def hdrDtQ1 : List UInt8 := [45, 47, 47, 65, 112, 112, 108, 101, 47, 47, 68, 84, 68, 32, 80, 76, 73, 83, 84, 32, 49, 46, 48, 47, 47, 69, 78]
private def hdrDtQ2 : List UInt8 := [104, 116, 116, 112, 58, 47, 47, 119, 119, 119, 46, 97, 112, 112, 108, 101, 46, 99, 111, 109, 47, 68, 84, 68, 115, 47, 80, 114, 111, 112, 101, 114, 116, 121, 76, 105, 115, 116, 45, 49, 46, 48, 46, 100, 116, 100]
private def hdrPlistName : List UInt8 := [112, 108, 105, 115, 116]
private def hdrPlistAttr : List UInt8 := [32, 118, 101, 114, 115, 105, 111, 110, 61]
private def hdrPlistVer : List UInt8 := [49, 46, 48]
private def hdrDictName : List UInt8 := [100, 105, 99, 116]

set_option maxRecDepth 2000 in
private theorem xmlHeaderBytes_decomp :
    xmlHeaderBytes =
      [60, 63] ++ hdrPiBody ++ [63, 62, 10, 60, 33, 68, 79, 67, 84, 89, 80, 69] ++
      hdrDtPre1 ++ [34] ++ hdrDtQ1 ++ [34, 32, 34] ++ hdrDtQ2 ++ [34, 62, 10, 60] ++
      hdrPlistName ++ hdrPlistAttr ++ [34] ++ hdrPlistVer ++ [34, 62, 10, 60] ++
      hdrDictName ++ [62, 10] := rfl

private theorem lex_header (rest : List UInt8) :
    Elixir.Pealist.Xml.Lexer.«tokenize/1» (bytesTerm (xmlHeaderBytes ++ rest).toArray) =
    Elixir.Pealist.Xml.Lexer.«lex/4» (bytesTerm (10 :: rest).toArray)
      (bytesTerm (xmlHeaderBytes ++ rest).toArray) (.integer 170)
      (.list [
        .tuple #[.atom "open_tag", bytesTerm [100, 105, 99, 116].toArray, .atom "false", .integer 164],
        .tuple #[.atom "text", bytesTerm #[10], .integer 163],
        .tuple #[.atom "open_tag", bytesTerm [112, 108, 105, 115, 116].toArray, .atom "false", .integer 142],
        .tuple #[.atom "text", bytesTerm #[10], .integer 141],
        .tuple #[.atom "text", bytesTerm #[10], .integer 38]
      ]) := by
  let piBody := hdrPiBody
  let dtPre1 := hdrDtPre1
  let dtQ1 := hdrDtQ1
  let dtQ2 := hdrDtQ2
  let plistName := hdrPlistName
  let plistAttr := hdrPlistAttr
  let plistVer := hdrPlistVer
  let dictName := hdrDictName
  let seen38 : List UInt8 := [60, 63] ++ piBody ++ [63, 62]
  let seen141 : List UInt8 := seen38 ++ [10, 60, 33, 68, 79, 67, 84, 89, 80, 69] ++ dtPre1 ++ [34] ++ dtQ1 ++ [34, 32, 34] ++ dtQ2 ++ [34, 62]
  let seen143 : List UInt8 := seen141 ++ [10, 60]
  let seen163 : List UInt8 := seen143 ++ plistName ++ plistAttr ++ [34] ++ plistVer ++ [34, 62]
  let seen164 : List UInt8 := seen163 ++ [10]
  have hl38 : seen38.length = 38 := by simp [seen38, piBody, hdrPiBody]
  have hl141 : seen141.length = 141 := by simp [seen141, hl38, dtPre1, dtQ1, dtQ2, hdrDtPre1, hdrDtQ1, hdrDtQ2]
  have hl143 : seen143.length = 143 := by simp [seen143, hl141]
  have hl163 : seen163.length = 163 := by simp [seen163, hl143, plistName, plistAttr, plistVer, hdrPlistName, hdrPlistAttr, hdrPlistVer]
  have hl164 : seen164.length = 164 := by simp [seen164, hl163]
  -- Tails with `rest`
  let tailAfterDict : List UInt8 := 10 :: rest
  let tailFromDict : List UInt8 := (60 :: dictName) ++ (62 :: tailAfterDict)
  let tailAfterPlist : List UInt8 := 10 :: tailFromDict
  let tailAfterPlistName : List UInt8 := plistAttr ++ (34 :: (plistVer ++ (34 :: 62 :: tailAfterPlist)))
  let tailAfterPlistLt : List UInt8 := plistName ++ tailAfterPlistName
  let tailFromPlist : List UInt8 := 60 :: tailAfterPlistLt
  let tailAfterDt : List UInt8 := 10 :: tailFromPlist
  let dtBody : List UInt8 := dtPre1 ++ (34 :: (dtQ1 ++ (34 :: 32 :: 34 :: (dtQ2 ++ (34 :: 62 :: tailAfterDt)))))
  let tailAfterDtLt : List UInt8 := [33, 68, 79, 67, 84, 89, 80, 69] ++ dtBody
  let tailFromDt : List UInt8 := 60 :: tailAfterDtLt
  let tailAfterPi : List UInt8 := 10 :: tailFromDt
  have hfull : xmlHeaderBytes ++ rest = 60 :: (63 :: (piBody ++ (63 :: 62 :: tailAfterPi))) := by
    rw [xmlHeaderBytes_decomp]
    simp only [piBody, dtPre1, dtQ1, dtQ2, plistName, plistAttr, plistVer, dictName,
      tailAfterPi, tailFromDt, tailAfterDtLt, dtBody, tailAfterDt, tailFromPlist,
      tailAfterPlistLt, tailAfterPlistName, tailAfterPlist, tailFromDict, tailAfterDict,
      List.append_assoc, List.cons_append, List.nil_append]
  have hfull38 : xmlHeaderBytes ++ rest = (seen38 ++ [10]) ++ (60 :: tailAfterDtLt) := by
    rw [xmlHeaderBytes_decomp]
    simp only [seen38, piBody, dtPre1, dtQ1, dtQ2, plistName, plistAttr, plistVer, dictName,
      tailAfterDtLt, dtBody, tailAfterDt, tailFromPlist,
      tailAfterPlistLt, tailAfterPlistName, tailAfterPlist, tailFromDict, tailAfterDict,
      List.append_assoc, List.cons_append, List.nil_append]
  have hfull141 : xmlHeaderBytes ++ rest = (seen141 ++ [10]) ++ (60 :: tailAfterPlistLt) := by
    rw [xmlHeaderBytes_decomp]
    simp only [seen141, seen38, piBody, dtPre1, dtQ1, dtQ2, plistName, plistAttr, plistVer, dictName,
      tailAfterPlistLt, tailAfterPlistName, tailAfterPlist,
      tailFromDict, tailAfterDict, List.append_assoc, List.cons_append, List.nil_append]
  have hfull143 : xmlHeaderBytes ++ rest = (seen143 ++ plistName) ++ tailAfterPlistName := by
    rw [xmlHeaderBytes_decomp]
    simp only [seen143, seen141, seen38, piBody, dtPre1, dtQ1, dtQ2, plistName, plistAttr, plistVer, dictName,
      tailAfterPlistName, tailAfterPlist,
      tailFromDict, tailAfterDict, List.append_assoc, List.cons_append, List.nil_append]
  have hfull163 : xmlHeaderBytes ++ rest = (seen163 ++ [10]) ++ (60 :: (dictName ++ (62 :: tailAfterDict))) := by
    rw [xmlHeaderBytes_decomp]
    simp only [seen163, seen143, seen141, seen38, piBody, dtPre1, dtQ1, dtQ2, plistName, plistAttr, plistVer, dictName,
      tailAfterDict, List.append_assoc, List.cons_append, List.nil_append]
  have hfull164 : xmlHeaderBytes ++ rest = (seen164 ++ (60 :: dictName)) ++ (62 :: tailAfterDict) := by
    rw [xmlHeaderBytes_decomp]
    simp only [seen164, seen163, seen143, seen141, seen38, piBody, dtPre1, dtQ1, dtQ2, plistName, plistAttr, plistVer, dictName,
      tailAfterDict, List.append_assoc, List.cons_append, List.nil_append]
  let orig := bytesTerm (xmlHeaderBytes ++ rest).toArray
  have h60 : ((60 : UInt8).toNat : Int) = 60 := rfl
  have h63 : ((63 : UInt8).toNat : Int) = 63 := rfl
  have h62 : ((62 : UInt8).toNat : Int) = 62 := rfl
  -- 1. tokenize -> lex (no BOM since first byte is 60 ≠ 239)
  have hstart : Elixir.Pealist.Xml.Lexer.«tokenize/1» orig =
      Elixir.Pealist.Xml.Lexer.«lex/4» orig orig (.integer 0) .nil := by
    have hm8 := matchInteger_8 60 (63 :: (piBody ++ (63 :: 62 :: tailAfterPi)))
    dsimp only [bytesTerm] at hm8
    dsimp only [orig, bytesTerm]
    rw [Elixir.Pealist.Xml.Lexer.«tokenize/1»]
    dsimp only
    rw [hfull, hm8]
    simp only [Lynx.Term.Bitstring.extract_some, h60]
  change Elixir.Pealist.Xml.Lexer.«tokenize/1» orig = _
  rw [hstart]
  -- 2. lex sees '<', enters lex_markup -> skip_pi -> lex tailAfterPi at pos 38
  have hpi : Elixir.Pealist.Xml.Lexer.«lex/4» (bytesTerm (60 :: (63 :: (piBody ++ (63 :: 62 :: tailAfterPi)))).toArray) orig (.integer 0) .nil =
      Elixir.Pealist.Xml.Lexer.«lex/4» (bytesTerm tailAfterPi.toArray) orig (.integer 38) .nil := by
    rw [Elixir.Pealist.Xml.Lexer.«lex/4».eq_1]
    simp only [matchEnd_cons, matchInteger_8, Lynx.Term.Bitstring.extract_some, matchTail_all_bytes, h60]
    rw [Elixir.Pealist.Xml.Lexer.«lex_markup/4».eq_1]
    have hpi_c : 63 :: (piBody ++ (63 :: 62 :: tailAfterPi)) =
        63 :: 120 :: 109 :: 108 :: 32 :: 118 :: 101 :: 114 ::
          ([115, 105, 111, 110, 61, 34, 49, 46, 48, 34, 32, 101, 110, 99, 111, 100, 105, 110, 103, 61, 34, 85, 84, 70, 45, 56, 34] ++ (63 :: 62 :: tailAfterPi)) := rfl
    have h24 : Lynx.Term.Bitstring.matchInteger (bytesTerm (63 :: (piBody ++ (63 :: 62 :: tailAfterPi))).toArray)
        (.integer 24) 1 Bool.false Bool.false =
        some (.integer 4159597, bytesTerm (108 :: 32 :: 118 :: 101 :: 114 :: ([115, 105, 111, 110, 61, 34, 49, 46, 48, 34, 32, 101, 110, 99, 111, 100, 105, 110, 103, 61, 34, 85, 84, 70, 45, 56, 34] ++ (63 :: 62 :: tailAfterPi))).toArray) := by
      rw [hpi_c]; exact matchInteger_24 63 120 109 _
    have h64 : Lynx.Term.Bitstring.matchInteger (bytesTerm (63 :: (piBody ++ (63 :: 62 :: tailAfterPi))).toArray)
        (.integer 64) 1 Bool.false Bool.false =
        some (.integer 4573525732763264370, bytesTerm ([115, 105, 111, 110, 61, 34, 49, 46, 48, 34, 32, 101, 110, 99, 111, 100, 105, 110, 103, 61, 34, 85, 84, 70, 45, 56, 34] ++ (63 :: 62 :: tailAfterPi)).toArray) := by
      rw [hpi_c]; exact matchInteger_64 63 120 109 108 32 118 101 114 _
    rw [h24, h64]
    simp only [Lynx.Term.Bitstring.extract_some, matchInteger_8, matchTail_all_bytes, h63, bind, Except.bind]
    have hadd : Erlang.erlang.«+/2» (.integer 0) (.integer 2) = .ok (.integer 2) := rfl
    rw [hadd]
    exact skip_pi_run piBody tailAfterPi orig 2 (.integer 0) .nil (by decide)
  change Elixir.Pealist.Xml.Lexer.«lex/4» (bytesTerm (xmlHeaderBytes ++ rest).toArray) orig (.integer 0) .nil = _
  rw [hfull, hpi]
  -- 3. '\n' before <!DOCTYPE
  have htext38 : Elixir.Pealist.Xml.Lexer.«lex/4» (bytesTerm tailAfterPi.toArray) orig (.integer 38) .nil =
      Elixir.Pealist.Xml.Lexer.«lex_markup/4» (bytesTerm tailAfterDtLt.toArray) orig (.integer 39)
        (.list [.tuple #[.atom "text", bytesTerm #[10], .integer 38]]) := by
    have h := lex_plain_text seen38 10 [] tailAfterDtLt .nil (by decide)
    rw [hl38, ← hfull38] at h
    exact h
  rw [htext38]
  -- 4. <!DOCTYPE ...> -> lex tailAfterDt at pos 141
  have hdt : Elixir.Pealist.Xml.Lexer.«lex_markup/4» (bytesTerm tailAfterDtLt.toArray) orig (.integer 39)
        (.list [.tuple #[.atom "text", bytesTerm #[10], .integer 38]]) =
      Elixir.Pealist.Xml.Lexer.«lex/4» (bytesTerm tailAfterDt.toArray) orig (.integer 141)
        (.list [.tuple #[.atom "text", bytesTerm #[10], .integer 38]]) := by
    rw [Elixir.Pealist.Xml.Lexer.«lex_markup/4».eq_1]
    have hdt_c : tailAfterDtLt = 33 :: 68 :: 79 :: 67 :: 84 :: 89 :: 80 :: 69 :: dtBody := rfl
    have h24 : Lynx.Term.Bitstring.matchInteger (bytesTerm tailAfterDtLt.toArray)
        (.integer 24) 1 Bool.false Bool.false =
        some (.integer 2180175, bytesTerm (67 :: 84 :: 89 :: 80 :: 69 :: dtBody).toArray) := by
      rw [hdt_c]; exact matchInteger_24 33 68 79 _
    have h64 : Lynx.Term.Bitstring.matchInteger (bytesTerm tailAfterDtLt.toArray)
        (.integer 64) 1 Bool.false Bool.false =
        some (.integer 2397128052264489029, bytesTerm dtBody.toArray) := by
      rw [hdt_c]; exact matchInteger_64 33 68 79 67 84 89 80 69 dtBody
    rw [h24, h64]
    simp only [Lynx.Term.Bitstring.extract_some, matchTail_all_bytes, bind, Except.bind]
    have hadd9 : Erlang.erlang.«+/2» (.integer 39) (.integer 9) = .ok (.integer ((48 : Nat) : Int)) := rfl
    rw [hadd9]
    dsimp only [dtBody]
    rw [skip_doctype_unquoted dtPre1 _ orig 48 (.integer 39) _ (by decide)]
    rw [show (48 + dtPre1.length : Nat) = 62 from rfl]
    rw [show (34 :: (dtQ1 ++ (34 :: 32 :: 34 :: (dtQ2 ++ (34 :: 62 :: tailAfterDt))))) =
        (34 :: dtQ1) ++ (34 :: (32 :: 34 :: (dtQ2 ++ (34 :: 62 :: tailAfterDt)))) from rfl]
    rw [skip_doctype_quoted dtQ1 _ orig 62 (.integer 39) _ (by decide)]
    rw [show (62 + dtQ1.length + 2 : Nat) = 91 from rfl]
    rw [show (32 :: 34 :: (dtQ2 ++ (34 :: 62 :: tailAfterDt))) =
        [32] ++ (34 :: (dtQ2 ++ (34 :: 62 :: tailAfterDt))) from rfl]
    rw [skip_doctype_unquoted [32] _ orig 91 (.integer 39) _ (by decide)]
    rw [show (91 + ([32] : List UInt8).length : Nat) = 92 from rfl]
    rw [show (34 :: (dtQ2 ++ (34 :: 62 :: tailAfterDt))) = (34 :: dtQ2) ++ (34 :: 62 :: tailAfterDt) from rfl]
    rw [skip_doctype_quoted dtQ2 (62 :: tailAfterDt) orig 92 (.integer 39) _ (by decide)]
    rw [show (92 + dtQ2.length + 2 : Nat) = 140 from rfl]
    rw [Elixir.Pealist.Xml.Lexer.«skip_doctype/7».eq_1]
    have hnil : Erlang.erlang.«/=/2» (.atom "nil") (.atom "nil") = .ok (.atom "false") := rfl
    have hmem62 : Lynx.Term.isMember (.integer 62) [.integer 34, .integer 39] = .atom "false" := rfl
    have heq0 : Erlang.erlang.«==/2» (.integer 0) (.integer 0) = .ok (.atom "true") := rfl
    simp only [matchEnd_cons, matchInteger_8, Lynx.Term.Bitstring.extract_some, matchTail_all_bytes,
      hnil, guard_atom_false, h62, hmem62, heq0, guard_atom_true, bind, Except.bind]
    rfl
  rw [hdt]
  -- 5. '\n' before <plist version="1.0">
  have htext141 : Elixir.Pealist.Xml.Lexer.«lex/4» (bytesTerm tailAfterDt.toArray) orig (.integer 141)
        (.list [.tuple #[.atom "text", bytesTerm #[10], .integer 38]]) =
      Elixir.Pealist.Xml.Lexer.«lex_markup/4» (bytesTerm tailAfterPlistLt.toArray) orig (.integer 142)
        (.list [.tuple #[.atom "text", bytesTerm #[10], .integer 141],
                .tuple #[.atom "text", bytesTerm #[10], .integer 38]]) := by
    have h := lex_plain_text seen141 10 [] tailAfterPlistLt
      (.list [.tuple #[.atom "text", bytesTerm #[10], .integer 38]]) (by decide)
    rw [hl141, ← hfull141] at h
    exact h
  rw [htext141]
  -- 6. <plist version="1.0"> -> lex tailAfterPlist at pos 163
  have hplist : Elixir.Pealist.Xml.Lexer.«lex_markup/4» (bytesTerm tailAfterPlistLt.toArray) orig (.integer 142)
        (.list [.tuple #[.atom "text", bytesTerm #[10], .integer 141],
                .tuple #[.atom "text", bytesTerm #[10], .integer 38]]) =
      Elixir.Pealist.Xml.Lexer.«lex/4» (bytesTerm tailAfterPlist.toArray) orig (.integer 163)
        (.list [.tuple #[.atom "open_tag", bytesTerm plistName.toArray, .atom "false", .integer 142],
                .tuple #[.atom "text", bytesTerm #[10], .integer 141],
                .tuple #[.atom "text", bytesTerm #[10], .integer 38]]) := by
    rw [Elixir.Pealist.Xml.Lexer.«lex_markup/4».eq_1]
    have hpl_c : tailAfterPlistLt = 112 :: 108 :: 105 :: 115 :: 116 :: 32 :: 118 :: 101 ::
        ([114, 115, 105, 111, 110, 61] ++ (34 :: (plistVer ++ (34 :: 62 :: tailAfterPlist)))) := rfl
    have h24 : Lynx.Term.Bitstring.matchInteger (bytesTerm tailAfterPlistLt.toArray)
        (.integer 24) 1 Bool.false Bool.false =
        some (.integer 7367785, bytesTerm (115 :: 116 :: 32 :: 118 :: 101 :: ([114, 115, 105, 111, 110, 61] ++ (34 :: (plistVer ++ (34 :: 62 :: tailAfterPlist))))).toArray) := by
      rw [hpl_c]; exact matchInteger_24 112 108 105 _
    have h64 : Lynx.Term.Bitstring.matchInteger (bytesTerm tailAfterPlistLt.toArray)
        (.integer 64) 1 Bool.false Bool.false =
        some (.integer 8100965774323119717, bytesTerm ([114, 115, 105, 111, 110, 61] ++ (34 :: (plistVer ++ (34 :: 62 :: tailAfterPlist)))).toArray) := by
      rw [hpl_c]; exact matchInteger_64 112 108 105 115 116 32 118 101 _
    have h8 : Lynx.Term.Bitstring.matchInteger (bytesTerm tailAfterPlistLt.toArray)
        (.integer 8) 1 Bool.false Bool.false =
        some (.integer 112, bytesTerm (108 :: 105 :: 115 :: 116 :: 32 :: 118 :: 101 :: ([114, 115, 105, 111, 110, 61] ++ (34 :: (plistVer ++ (34 :: 62 :: tailAfterPlist))))).toArray) := by
      rw [hpl_c]; exact matchInteger_8 112 _
    rw [h24, h64, h8]
    simp only [Lynx.Term.Bitstring.extract_some, bind, Except.bind]
    have hadd143 : Erlang.erlang.«+/2» (.integer 142) (.integer 1) = .ok (.integer ((143 : Nat) : Int)) := rfl
    rw [hadd143]
    dsimp only [tailAfterPlistLt]
    rw [scan_open_tag_name_run plistName tailAfterPlistName orig 143 _ (.integer 142) _ (by decide)]
    rw [show (143 + plistName.length : Nat) = 148 from rfl]
    rw [Elixir.Pealist.Xml.Lexer.«scan_open_tag_name/6».eq_1]
    have h32c : tailAfterPlistName = 32 :: ([118, 101, 114, 115, 105, 111, 110, 61] ++ (34 :: (plistVer ++ (34 :: 62 :: tailAfterPlist)))) := rfl
    rw [h32c]
    simp only [matchInteger_8, Lynx.Term.Bitstring.extract_some, matchTail_all_bytes]
    rw [is_name_byte_32, guard_atom_false]
    have hneq148 : Erlang.erlang.«==/2» (.integer ((148 : Nat) : Int)) (.integer ((143 : Nat) : Int)) = .ok (.atom "false") := rfl
    have hsub5 : Erlang.erlang.«-/2» (.integer ((148 : Nat) : Int)) (.integer ((143 : Nat) : Int)) = .ok (.integer 5) := rfl
    simp only [bind, Except.bind, hneq148, hsub5]
    have hslice_plist : Elixir.Pealist.Xml.Lexer.«slice_bytes/3» orig (.integer ((143 : Nat) : Int)) (.integer 5) = .ok (bytesTerm plistName.toArray) := by
      have h := slice_bytes_mid seen143 plistName tailAfterPlistName
      rw [hl143, ← hfull143] at h
      exact h
    rw [hslice_plist]
    simp only [valid_utf8_ascii plistName (by decide), isMember_true_false_nil, guard_atom_false]
    rw [← h32c]
    dsimp only [tailAfterPlistName]
    rw [read_tag_rest_unquoted plistAttr _ orig 148 _ (.integer 142) _ (by decide)]
    rw [show (148 + plistAttr.length : Nat) = 157 from rfl]
    rw [show (34 :: (plistVer ++ (34 :: 62 :: tailAfterPlist))) = (34 :: plistVer) ++ (34 :: 62 :: tailAfterPlist) from rfl]
    rw [read_tag_rest_quoted plistVer (62 :: tailAfterPlist) orig 157 _ (.integer 142) _ (by decide)]
    rw [show (157 + plistVer.length + 2 : Nat) = 162 from rfl]
    rw [Elixir.Pealist.Xml.Lexer.«read_tag_rest/7».eq_1]
    have hnil : Erlang.erlang.«/=/2» (.atom "nil") (.atom "nil") = .ok (.atom "false") := rfl
    have hmem62 : Lynx.Term.isMember (.integer 62) [.integer 34, .integer 39] = .atom "false" := rfl
    simp only [matchEnd_cons, matchInteger_8, Lynx.Term.Bitstring.extract_some, matchTail_all_bytes,
      hnil, guard_atom_false, h62, hmem62, bind, Except.bind]
    rfl
  rw [hplist]
  -- 7. '\n' before <dict>
  have htext163 : Elixir.Pealist.Xml.Lexer.«lex/4» (bytesTerm tailAfterPlist.toArray) orig (.integer 163)
        (.list [.tuple #[.atom "open_tag", bytesTerm plistName.toArray, .atom "false", .integer 142],
                .tuple #[.atom "text", bytesTerm #[10], .integer 141],
                .tuple #[.atom "text", bytesTerm #[10], .integer 38]]) =
      Elixir.Pealist.Xml.Lexer.«lex_markup/4» (bytesTerm (dictName ++ (62 :: tailAfterDict)).toArray)
        orig (.integer 164)
        (.list [.tuple #[.atom "text", bytesTerm #[10], .integer 163],
                .tuple #[.atom "open_tag", bytesTerm plistName.toArray, .atom "false", .integer 142],
                .tuple #[.atom "text", bytesTerm #[10], .integer 141],
                .tuple #[.atom "text", bytesTerm #[10], .integer 38]]) := by
    have h := lex_plain_text seen163 10 [] (dictName ++ (62 :: tailAfterDict))
      (.list [.tuple #[.atom "open_tag", bytesTerm plistName.toArray, .atom "false", .integer 142],
              .tuple #[.atom "text", bytesTerm #[10], .integer 141],
              .tuple #[.atom "text", bytesTerm #[10], .integer 38]]) (by decide)
    rw [hl163, ← hfull163] at h
    exact h
  rw [htext163]
  -- 8. <dict> -> lex (10 :: rest) at pos 170
  have hdict := lex_markup_open_tag seen164 100 105 99 [116] tailAfterDict
    (.list [.tuple #[.atom "text", bytesTerm #[10], .integer 163],
            .tuple #[.atom "open_tag", bytesTerm plistName.toArray, .atom "false", .integer 142],
            .tuple #[.atom "text", bytesTerm #[10], .integer 141],
            .tuple #[.atom "text", bytesTerm #[10], .integer 38]]) (by decide)
  dsimp only [dictName, hdrDictName] at hfull164
  rw [hl164, ← hfull164] at hdict
  exact hdict

private theorem lex_entry_msg (seen after : List UInt8) (acc : Lynx.Term) :
    Elixir.Pealist.Xml.Lexer.«lex/4» (bytesTerm (10 :: xmlEntryMsgBytes ++ after).toArray)
      (bytesTerm (seen ++ 10 :: xmlEntryMsgBytes ++ after).toArray) (.integer seen.length) acc =
    Elixir.Pealist.Xml.Lexer.«lex/4» (bytesTerm (10 :: after).toArray)
      (bytesTerm (seen ++ 10 :: xmlEntryMsgBytes ++ after).toArray) (.integer ((seen.length + 49 : Nat) : Int))
      (.cons (.tuple #[.atom "close_tag", bytesTerm [115, 116, 114, 105, 110, 103].toArray, .integer ((seen.length + 40 : Nat) : Int)])
        (.cons (.tuple #[.atom "text", bytesTerm vResBytes.toArray, .integer ((seen.length + 34 : Nat) : Int)])
          (.cons (.tuple #[.atom "open_tag", bytesTerm [115, 116, 114, 105, 110, 103].toArray, .atom "false", .integer ((seen.length + 26 : Nat) : Int)])
            (.cons (.tuple #[.atom "text", bytesTerm #[10, 9], .integer ((seen.length + 24 : Nat) : Int)])
              (.cons (.tuple #[.atom "close_tag", bytesTerm [107, 101, 121].toArray, .integer ((seen.length + 18 : Nat) : Int)])
                (.cons (.tuple #[.atom "text", bytesTerm kMsgBytes.toArray, .integer ((seen.length + 7 : Nat) : Int)])
                  (.cons (.tuple #[.atom "open_tag", bytesTerm [107, 101, 121].toArray, .atom "false", .integer ((seen.length + 2 : Nat) : Int)])
                    (.cons (.tuple #[.atom "text", bytesTerm #[10, 9], .integer seen.length]) acc)))))))) := by
  let keyN : List UInt8 := [107, 101, 121]
  let strN : List UInt8 := [115, 116, 114, 105, 110, 103]
  let s1 := seen ++ [10, 9]
  let s2 := s1 ++ [60, 107, 101, 121, 62]
  let s3 := s2 ++ kMsgBytes
  let s4 := s3 ++ [60, 47, 107, 101, 121, 62]
  let s5 := s4 ++ [10, 9]
  let s6 := s5 ++ [60, 115, 116, 114, 105, 110, 103, 62]
  let s7 := s6 ++ vResBytes
  let r7 : List UInt8 := 10 :: after
  let r6 : List UInt8 := (47 :: strN) ++ (62 :: r7)
  let r5 : List UInt8 := vResBytes ++ (60 :: r6)
  let r4 : List UInt8 := strN ++ (62 :: r5)
  let r3 : List UInt8 := [10, 9] ++ (60 :: r4)
  let r2 : List UInt8 := (47 :: keyN) ++ (62 :: r3)
  let r1 : List UInt8 := kMsgBytes ++ (60 :: r2)
  let r0 : List UInt8 := keyN ++ (62 :: r1)
  have hconst : (10 :: xmlEntryMsgBytes : List UInt8) =
      [10, 9, 60] ++ keyN ++ [62] ++ kMsgBytes ++ [60, 47] ++ keyN ++ [62, 10, 9, 60] ++ strN ++ [62] ++ vResBytes ++ [60, 47] ++ strN ++ [62, 10] := rfl
  have hr : 10 :: xmlEntryMsgBytes ++ after = [10, 9] ++ (60 :: r0) := by
    rw [hconst]
    simp only [r0, r1, r2, r3, r4, r5, r6, r7, List.append_assoc, List.cons_append, List.nil_append]
  have hs0 : seen ++ 10 :: xmlEntryMsgBytes ++ after = (seen ++ [10, 9]) ++ (60 :: r0) := by
    simp only [hr, List.append_assoc]
  have hs1 : seen ++ 10 :: xmlEntryMsgBytes ++ after = (s1 ++ (60 :: keyN)) ++ (62 :: r1) := by
    simp only [hs0, s1, r0, List.append_assoc, List.cons_append]
  have hs2 : seen ++ 10 :: xmlEntryMsgBytes ++ after = (s2 ++ kMsgBytes) ++ (60 :: r2) := by
    simp only [hs1, s2, r1, keyN, List.append_assoc, List.cons_append, List.nil_append]
  have hs3 : seen ++ 10 :: xmlEntryMsgBytes ++ after = (s3 ++ (60 :: 47 :: keyN)) ++ (62 :: r3) := by
    simp only [hs2, s3, r2, List.append_assoc, List.cons_append]
  have hs4 : seen ++ 10 :: xmlEntryMsgBytes ++ after = (s4 ++ [10, 9]) ++ (60 :: r4) := by
    simp only [hs3, s4, r3, keyN, List.append_assoc, List.cons_append, List.nil_append]
  have hs5 : seen ++ 10 :: xmlEntryMsgBytes ++ after = (s5 ++ (60 :: strN)) ++ (62 :: r5) := by
    simp only [hs4, s5, r4, List.append_assoc, List.cons_append]
  have hs6 : seen ++ 10 :: xmlEntryMsgBytes ++ after = (s6 ++ vResBytes) ++ (60 :: r6) := by
    simp only [hs5, s6, r5, strN, List.append_assoc, List.cons_append, List.nil_append]
  have hs7 : seen ++ 10 :: xmlEntryMsgBytes ++ after = (s7 ++ (60 :: 47 :: strN)) ++ (62 :: r7) := by
    simp only [hs6, s7, r6, List.append_assoc, List.cons_append]
  have hl1 : s1.length = seen.length + 2 := by simp [s1]
  have hl2 : s2.length = seen.length + 7 := by simp [s2, hl1]
  have hl3 : s3.length = seen.length + 18 := by simp [s3, hl2, kMsgBytes]
  have hl4 : s4.length = seen.length + 24 := by simp [s4, hl3]
  have hl5 : s5.length = seen.length + 26 := by simp [s5, hl4]
  have hl6 : s6.length = seen.length + 34 := by simp [s6, hl5]
  have hl7 : s7.length = seen.length + 40 := by simp [s7, hl6, vResBytes]
  rw [hs0, hr, lex_plain_text seen 10 [9] r0 acc (by decide)]
  rw [← hs0, hs1, show seen.length + ([10, 9] : List UInt8).length = s1.length from by simp [hl1]]
  dsimp only [r0]
  rw [lex_markup_open_tag s1 107 101 121 [] r1 _ (by decide)]
  rw [← hs1, hs2, show s1.length + keyN.length + 2 = s2.length from by simp [hl1, hl2, keyN]]
  dsimp only [r1, kMsgBytes]
  rw [lex_plain_text s2 77 [101, 115, 115, 97, 103, 101, 84, 121, 112, 101] r2 _ (by decide)]
  dsimp only [kMsgBytes] at hs2
  rw [← hs2, hs3, show s2.length + ([77, 101, 115, 115, 97, 103, 101, 84, 121, 112, 101] : List UInt8).length = s3.length from by simp [hl2, hl3]]
  dsimp only [r2]
  rw [lex_markup_close_tag s3 107 101 121 [] r3 _ (by decide)]
  rw [← hs3, hs4, show s3.length + keyN.length + 3 = s4.length from by simp [hl3, hl4, keyN]]
  dsimp only [r3]
  rw [lex_plain_text s4 10 [9] r4 _ (by decide)]
  rw [← hs4, hs5, show s4.length + ([10, 9] : List UInt8).length = s5.length from by simp [hl4, hl5]]
  dsimp only [r4]
  rw [lex_markup_open_tag s5 115 116 114 [105, 110, 103] r5 _ (by decide)]
  rw [← hs5, hs6, show s5.length + strN.length + 2 = s6.length from by simp [hl5, hl6, strN]]
  dsimp only [r5, vResBytes]
  rw [lex_plain_text s6 82 [101, 115, 117, 108, 116] r6 _ (by decide)]
  dsimp only [vResBytes] at hs6
  rw [← hs6, hs7, show s6.length + ([82, 101, 115, 117, 108, 116] : List UInt8).length = s7.length from by simp [hl6, hl7]]
  dsimp only [r6]
  rw [lex_markup_close_tag s7 115 116 114 [105, 110, 103] r7 _ (by decide)]
  rw [← hs7]
  simp only [hl1, hl2, hl3, hl4, hl5, hl6, hl7, List.length_cons, List.length_nil]
  rfl

private theorem lex_entry_num (seen after : List UInt8) (acc : Lynx.Term) :
    Elixir.Pealist.Xml.Lexer.«lex/4» (bytesTerm (10 :: xmlEntryNumBytes ++ after).toArray)
      (bytesTerm (seen ++ 10 :: xmlEntryNumBytes ++ after).toArray) (.integer seen.length) acc =
    Elixir.Pealist.Xml.Lexer.«lex/4» (bytesTerm (10 :: after).toArray)
      (bytesTerm (seen ++ 10 :: xmlEntryNumBytes ++ after).toArray) (.integer ((seen.length + 41 : Nat) : Int))
      (.cons (.tuple #[.atom "close_tag", bytesTerm [105, 110, 116, 101, 103, 101, 114].toArray, .integer ((seen.length + 31 : Nat) : Int)])
        (.cons (.tuple #[.atom "text", bytesTerm #[48], .integer ((seen.length + 30 : Nat) : Int)])
          (.cons (.tuple #[.atom "open_tag", bytesTerm [105, 110, 116, 101, 103, 101, 114].toArray, .atom "false", .integer ((seen.length + 21 : Nat) : Int)])
            (.cons (.tuple #[.atom "text", bytesTerm #[10, 9], .integer ((seen.length + 19 : Nat) : Int)])
              (.cons (.tuple #[.atom "close_tag", bytesTerm [107, 101, 121].toArray, .integer ((seen.length + 13 : Nat) : Int)])
                (.cons (.tuple #[.atom "text", bytesTerm kNumBytes.toArray, .integer ((seen.length + 7 : Nat) : Int)])
                  (.cons (.tuple #[.atom "open_tag", bytesTerm [107, 101, 121].toArray, .atom "false", .integer ((seen.length + 2 : Nat) : Int)])
                    (.cons (.tuple #[.atom "text", bytesTerm #[10, 9], .integer seen.length]) acc)))))))) := by
  let keyN : List UInt8 := [107, 101, 121]
  let intN : List UInt8 := [105, 110, 116, 101, 103, 101, 114]
  let s1 := seen ++ [10, 9]
  let s2 := s1 ++ [60, 107, 101, 121, 62]
  let s3 := s2 ++ kNumBytes
  let s4 := s3 ++ [60, 47, 107, 101, 121, 62]
  let s5 := s4 ++ [10, 9]
  let s6 := s5 ++ [60, 105, 110, 116, 101, 103, 101, 114, 62]
  let s7 := s6 ++ [48]
  let r7 : List UInt8 := 10 :: after
  let r6 : List UInt8 := (47 :: intN) ++ (62 :: r7)
  let r5 : List UInt8 := [48] ++ (60 :: r6)
  let r4 : List UInt8 := intN ++ (62 :: r5)
  let r3 : List UInt8 := [10, 9] ++ (60 :: r4)
  let r2 : List UInt8 := (47 :: keyN) ++ (62 :: r3)
  let r1 : List UInt8 := kNumBytes ++ (60 :: r2)
  let r0 : List UInt8 := keyN ++ (62 :: r1)
  have hconst : (10 :: xmlEntryNumBytes : List UInt8) =
      [10, 9, 60] ++ keyN ++ [62] ++ kNumBytes ++ [60, 47] ++ keyN ++ [62, 10, 9, 60] ++ intN ++ [62, 48, 60, 47] ++ intN ++ [62, 10] := rfl
  have hr : 10 :: xmlEntryNumBytes ++ after = [10, 9] ++ (60 :: r0) := by
    rw [hconst]
    simp only [r0, r1, r2, r3, r4, r5, r6, r7, List.append_assoc, List.cons_append, List.nil_append]
  have hs0 : seen ++ 10 :: xmlEntryNumBytes ++ after = (seen ++ [10, 9]) ++ (60 :: r0) := by
    simp only [hr, List.append_assoc]
  have hs1 : seen ++ 10 :: xmlEntryNumBytes ++ after = (s1 ++ (60 :: keyN)) ++ (62 :: r1) := by
    simp only [hs0, s1, r0, List.append_assoc, List.cons_append]
  have hs2 : seen ++ 10 :: xmlEntryNumBytes ++ after = (s2 ++ kNumBytes) ++ (60 :: r2) := by
    simp only [hs1, s2, r1, keyN, List.append_assoc, List.cons_append, List.nil_append]
  have hs3 : seen ++ 10 :: xmlEntryNumBytes ++ after = (s3 ++ (60 :: 47 :: keyN)) ++ (62 :: r3) := by
    simp only [hs2, s3, r2, List.append_assoc, List.cons_append]
  have hs4 : seen ++ 10 :: xmlEntryNumBytes ++ after = (s4 ++ [10, 9]) ++ (60 :: r4) := by
    simp only [hs3, s4, r3, keyN, List.append_assoc, List.cons_append, List.nil_append]
  have hs5 : seen ++ 10 :: xmlEntryNumBytes ++ after = (s5 ++ (60 :: intN)) ++ (62 :: r5) := by
    simp only [hs4, s5, r4, List.append_assoc, List.cons_append]
  have hs6 : seen ++ 10 :: xmlEntryNumBytes ++ after = (s6 ++ [48]) ++ (60 :: r6) := by
    simp only [hs5, s6, r5, intN, List.append_assoc, List.cons_append, List.nil_append]
  have hs7 : seen ++ 10 :: xmlEntryNumBytes ++ after = (s7 ++ (60 :: 47 :: intN)) ++ (62 :: r7) := by
    simp only [hs6, s7, r6, List.append_assoc, List.cons_append]
  have hl1 : s1.length = seen.length + 2 := by simp [s1]
  have hl2 : s2.length = seen.length + 7 := by simp [s2, hl1]
  have hl3 : s3.length = seen.length + 13 := by simp [s3, hl2, kNumBytes]
  have hl4 : s4.length = seen.length + 19 := by simp [s4, hl3]
  have hl5 : s5.length = seen.length + 21 := by simp [s5, hl4]
  have hl6 : s6.length = seen.length + 30 := by simp [s6, hl5]
  have hl7 : s7.length = seen.length + 31 := by simp [s7, hl6]
  rw [hs0, hr, lex_plain_text seen 10 [9] r0 acc (by decide)]
  rw [← hs0, hs1, show seen.length + ([10, 9] : List UInt8).length = s1.length from by simp [hl1]]
  dsimp only [r0]
  rw [lex_markup_open_tag s1 107 101 121 [] r1 _ (by decide)]
  rw [← hs1, hs2, show s1.length + keyN.length + 2 = s2.length from by simp [hl1, hl2, keyN]]
  dsimp only [r1, kNumBytes]
  rw [lex_plain_text s2 78 [117, 109, 98, 101, 114] r2 _ (by decide)]
  dsimp only [kNumBytes] at hs2
  rw [← hs2, hs3, show s2.length + ([78, 117, 109, 98, 101, 114] : List UInt8).length = s3.length from by simp [hl2, hl3]]
  dsimp only [r2]
  rw [lex_markup_close_tag s3 107 101 121 [] r3 _ (by decide)]
  rw [← hs3, hs4, show s3.length + keyN.length + 3 = s4.length from by simp [hl3, hl4, keyN]]
  dsimp only [r3]
  rw [lex_plain_text s4 10 [9] r4 _ (by decide)]
  rw [← hs4, hs5, show s4.length + ([10, 9] : List UInt8).length = s5.length from by simp [hl4, hl5]]
  dsimp only [r4]
  rw [lex_markup_open_tag s5 105 110 116 [101, 103, 101, 114] r5 _ (by decide)]
  rw [← hs5, hs6, show s5.length + intN.length + 2 = s6.length from by simp [hl5, hl6, intN]]
  dsimp only [r5]
  rw [lex_plain_text s6 48 [] r6 _ (by decide)]
  rw [← hs6, hs7, show s6.length + ([48] : List UInt8).length = s7.length from by simp [hl6, hl7]]
  dsimp only [r6]
  rw [lex_markup_close_tag s7 105 110 116 [101, 103, 101, 114] r7 _ (by decide)]
  rw [← hs7]
  simp only [hl1, hl2, hl3, hl4, hl5, hl6, hl7, List.length_cons, List.length_nil]
  rfl

private theorem lex_footer (seen : List UInt8) (acc : Lynx.Term) :
    Elixir.Pealist.Xml.Lexer.«lex/4» (bytesTerm (10 :: xmlFooterBytes).toArray)
      (bytesTerm (seen ++ 10 :: xmlFooterBytes).toArray) (.integer seen.length) acc =
    (do
      let rev ← Erlang.lists.«reverse/1»
        (.cons (.tuple #[.atom "text", bytesTerm #[10], .integer ((seen.length + 17 : Nat) : Int)])
          (.cons (.tuple #[.atom "close_tag", bytesTerm [112, 108, 105, 115, 116].toArray, .integer ((seen.length + 9 : Nat) : Int)])
            (.cons (.tuple #[.atom "text", bytesTerm #[10], .integer ((seen.length + 8 : Nat) : Int)])
              (.cons (.tuple #[.atom "close_tag", bytesTerm [100, 105, 99, 116].toArray, .integer ((seen.length + 1 : Nat) : Int)])
                (.cons (.tuple #[.atom "text", bytesTerm #[10], .integer seen.length]) acc)))))
      pure (.tuple #[.atom "ok", rev])) := by
  let dictN : List UInt8 := [100, 105, 99, 116]
  let plistN : List UInt8 := [112, 108, 105, 115, 116]
  let s1 := seen ++ [10]
  let s2 := s1 ++ [60, 47, 100, 105, 99, 116, 62]
  let s3 := s2 ++ [10]
  let s4 := s3 ++ [60, 47, 112, 108, 105, 115, 116, 62]
  let r3 : List UInt8 := [10]
  let r2 : List UInt8 := (47 :: plistN) ++ (62 :: r3)
  let r1 : List UInt8 := [10] ++ (60 :: r2)
  let r0 : List UInt8 := (47 :: dictN) ++ (62 :: r1)
  have hr : (10 :: xmlFooterBytes : List UInt8) = [10] ++ (60 :: r0) := rfl
  have hs0 : seen ++ 10 :: xmlFooterBytes = (seen ++ [10]) ++ (60 :: r0) := by
    simp only [hr, List.append_assoc]
  have hs1 : seen ++ 10 :: xmlFooterBytes = (s1 ++ (60 :: 47 :: dictN)) ++ (62 :: r1) := by
    simp only [hs0, s1, r0, List.append_assoc, List.cons_append]
  have hs2 : seen ++ 10 :: xmlFooterBytes = (s2 ++ [10]) ++ (60 :: r2) := by
    simp only [hs1, s2, r1, dictN, List.append_assoc, List.cons_append, List.nil_append]
  have hs3 : seen ++ 10 :: xmlFooterBytes = (s3 ++ (60 :: 47 :: plistN)) ++ (62 :: r3) := by
    simp only [hs2, s3, r2, List.append_assoc, List.cons_append]
  have hs4 : seen ++ 10 :: xmlFooterBytes = s4 ++ r3 := by
    simp only [hs3, s4, plistN, List.append_assoc, List.cons_append, List.nil_append]
  have hl1 : s1.length = seen.length + 1 := by simp [s1]
  have hl2 : s2.length = seen.length + 8 := by simp [s2, hl1]
  have hl3 : s3.length = seen.length + 9 := by simp [s3, hl2]
  have hl4 : s4.length = seen.length + 17 := by simp [s4, hl3]
  rw [hs0, hr, lex_plain_text seen 10 [] r0 acc (by decide)]
  rw [← hs0, hs1, show seen.length + ([10] : List UInt8).length = s1.length from by simp [hl1]]
  dsimp only [r0]
  rw [lex_markup_close_tag s1 100 105 99 [116] r1 _ (by decide)]
  rw [← hs1, hs2, show s1.length + dictN.length + 3 = s2.length from by simp [hl1, hl2, dictN]]
  dsimp only [r1]
  rw [lex_plain_text s2 10 [] r2 _ (by decide)]
  rw [← hs2, hs3, show s2.length + ([10] : List UInt8).length = s3.length from by simp [hl2, hl3]]
  dsimp only [r2]
  rw [lex_markup_close_tag s3 112 108 105 [115, 116] r3 _ (by decide)]
  rw [← hs3, hs4, show s3.length + plistN.length + 3 = s4.length from by simp [hl3, hl4, plistN]]
  dsimp only [r3]
  rw [lex_trailing_text s4 10 [] _ (by decide)]
  simp only [hl1, hl2, hl3, hl4]

private def defaultDecodeOpts : Lynx.Term :=
  .map [(.atom "__struct__", .atom "Elixir.Pealist.DecodeOptions"),
        (.atom "decode_xml_uid_dicts", .atom "true"),
        (.atom "dict_format", .atom "map"),
        (.atom "duplicate_keys", .atom "last_wins"),
        (.atom "max_depth", .integer 256),
        (.atom "max_nodes", .integer 1000000)]

private theorem parse_xml_int_zero (off : Lynx.Term) :
    Elixir.Pealist.Xml.Decode.«parse_xml_int/2» (bytesTerm #[48]) off =
      .ok (.tuple #[.atom "ok", .integer 0]) := by
  have htrim : Elixir.Pealist.Xml.Decode.«trim_leading_ws/1» (bytesTerm #[48]) = .ok (bytesTerm #[48]) := by
    rw [Elixir.Pealist.Xml.Decode.«trim_leading_ws/1».eq_1]; rfl
  have hsign : Elixir.Pealist.Xml.Decode.«strip_sign/1» (bytesTerm #[48]) =
      .ok (.tuple #[.atom "false", bytesTerm #[48]]) := rfl
  have hbase : Elixir.Pealist.Xml.Decode.«strip_base/1» (bytesTerm #[48]) =
      .ok (.tuple #[.integer 10, bytesTerm #[48]]) := rfl
  have h1 : Lynx.Term.Bitstring.matchEnd (bytesTerm #[48]) = false := rfl
  have h2 : Lynx.Term.Bitstring.matchInteger (bytesTerm #[48]) (.integer 8) 1 Bool.false Bool.false =
      some (.integer 48, bytesTerm #[]) := rfl
  have h3 : Lynx.Term.Bitstring.matchTail (bytesTerm #[]) (.atom "all") 8 = true := rfl
  have hscan : Elixir.Pealist.Xml.Decode.«scan_int_digits/3» (bytesTerm #[48]) (.integer 10)
      (.integer 0) = .ok (.tuple #[.atom "ok", .integer 1]) := by
    rw [Elixir.Pealist.Xml.Decode.«scan_int_digits/3».eq_1]
    have hgt0 : Erlang.erlang.«>/2» (.integer 0) (.integer 0) = .ok (.atom "false") := rfl
    have hmem : Lynx.Term.isMember (.integer 48) [.integer 32, .integer 9, .integer 10, .integer 13] = .atom "false" := rfl
    have hge : Erlang.erlang.«>=/2» (.integer 48) (.integer 48) = .ok (.atom "true") := rfl
    have hle : Erlang.erlang.«=</2» (.integer 48) (.integer 57) = .ok (.atom "true") := rfl
    have hand_f : Lynx.Except.andAlso (.ok (.atom "false")) (.ok (.atom "false")) = .ok (.atom "false") := rfl
    have hand_t : Lynx.Except.andAlso (.ok (.atom "true")) (.ok (.atom "true")) = .ok (.atom "true") := rfl
    have hadd1 : Erlang.erlang.«+/2» (.integer 0) (.integer 1) = .ok (.integer 1) := rfl
    simp only [h1, h2, h3, Lynx.Term.Bitstring.extract_some, hgt0, hmem, hand_f, guard_atom_false,
      hge, hle, hand_t, guard_atom_true, hadd1, bind, Except.bind]
    rw [Elixir.Pealist.Xml.Decode.«scan_int_digits/3».eq_1]
    rfl
  have hdec : Elixir.Pealist.Xml.Decode.«decode_int_digits/2» (bytesTerm #[48]) (.integer 10) =
      .ok (.integer 0) := by
    have hsmall : Elixir.Pealist.Xml.Decode.«parse_dec_small/2» (bytesTerm #[48]) (.integer 0) =
        .ok (.integer 0) := by
      rw [Elixir.Pealist.Xml.Decode.«parse_dec_small/2».eq_1]
      have hmul : Erlang.erlang.«*/2» (.integer 0) (.integer 10) = .ok (.integer 0) := rfl
      have hsub : Erlang.erlang.«-/2» (.integer 48) (.integer 48) = .ok (.integer 0) := rfl
      have hadd : Erlang.erlang.«+/2» (.integer 0) (.integer 0) = .ok (.integer 0) := rfl
      simp only [h1, h2, h3, Lynx.Term.Bitstring.extract_some, hmul, hsub, hadd, bind, Except.bind]
      rw [Elixir.Pealist.Xml.Decode.«parse_dec_small/2».eq_1]
      rfl
    rw [Elixir.Pealist.Xml.Decode.«decode_int_digits/2»]
    have hsz : Erlang.erlang.«byte_size/1» (bytesTerm #[48]) = .ok (.integer 1) := rfl
    have hle18 : Erlang.erlang.«=</2» (.integer 1) (.integer 18) = .ok (.atom "true") := rfl
    simp only [hsz, hle18, Lynx.Except.tryWith, bind, Except.bind, pure, Except.pure, guard_atom_true, hsmall]
  have hmb : Lynx.Term.Bitstring.matchBinary (bytesTerm #[48]) (.integer 1) 8 =
      some (bytesTerm #[48], bytesTerm #[]) := rfl
  dsimp only [Elixir.Pealist.Xml.Decode.«parse_xml_int/2», bytesTerm]
  simp only [bytesTerm] at htrim hsign hbase hscan hdec hmb h3
  simp only [htrim, hsign, hbase, hscan, hmb, h3, Lynx.Term.Bitstring.extract_some, hdec,
    bind, Except.bind, pure, Except.pure]
  rfl

private theorem ws_only_10 : Elixir.Pealist.Xml.Decode.«ws_only?/1» (bytesTerm #[10]) = .ok (.atom "true") := by
  rw [Elixir.Pealist.Xml.Decode.«ws_only?/1».eq_1]
  have h1 : Lynx.Term.Bitstring.matchEnd (bytesTerm #[10]) = false := rfl
  have h2 : Lynx.Term.Bitstring.matchInteger (bytesTerm #[10]) (.integer 8) 1 Bool.false Bool.false =
      some (.integer 10, bytesTerm #[]) := rfl
  have h3 : Lynx.Term.Bitstring.matchTail (bytesTerm #[]) (.atom "all") 8 = true := rfl
  have h4 : Lynx.Term.isMember (.integer 10) [.integer 32, .integer 9, .integer 10, .integer 13] = .atom "true" := rfl
  simp only [h1, h2, h3, h4, Lynx.Term.Bitstring.extract_some, guard_atom_true]
  rw [Elixir.Pealist.Xml.Decode.«ws_only?/1».eq_1]; rfl

private theorem ws_only_10_9 : Elixir.Pealist.Xml.Decode.«ws_only?/1» (bytesTerm #[10, 9]) = .ok (.atom "true") := by
  rw [Elixir.Pealist.Xml.Decode.«ws_only?/1».eq_1]
  have h1 : Lynx.Term.Bitstring.matchEnd (bytesTerm #[10, 9]) = false := rfl
  have h2 : Lynx.Term.Bitstring.matchInteger (bytesTerm #[10, 9]) (.integer 8) 1 Bool.false Bool.false =
      some (.integer 10, bytesTerm #[9]) := rfl
  have h3 : Lynx.Term.Bitstring.matchTail (bytesTerm #[9]) (.atom "all") 8 = true := rfl
  have h4 : Lynx.Term.isMember (.integer 10) [.integer 32, .integer 9, .integer 10, .integer 13] = .atom "true" := rfl
  simp only [h1, h2, h3, h4, Lynx.Term.Bitstring.extract_some, guard_atom_true]
  rw [Elixir.Pealist.Xml.Decode.«ws_only?/1».eq_1]
  have h5 : Lynx.Term.Bitstring.matchEnd (bytesTerm #[9]) = false := rfl
  have h6 : Lynx.Term.Bitstring.matchInteger (bytesTerm #[9]) (.integer 8) 1 Bool.false Bool.false =
      some (.integer 9, bytesTerm #[]) := rfl
  have h7 : Lynx.Term.Bitstring.matchTail (bytesTerm #[]) (.atom "all") 8 = true := rfl
  have h8 : Lynx.Term.isMember (.integer 9) [.integer 32, .integer 9, .integer 10, .integer 13] = .atom "true" := rfl
  simp only [h5, h6, h7, h8, Lynx.Term.Bitstring.extract_some, guard_atom_true]
  rw [Elixir.Pealist.Xml.Decode.«ws_only?/1».eq_1]; rfl

private theorem skip_ws_text_10 (off rest : Lynx.Term) :
    Elixir.Pealist.Xml.Decode.«skip_ws/1» (.cons (.tuple #[.atom "text", bytesTerm #[10], off]) rest) =
      Elixir.Pealist.Xml.Decode.«skip_ws/1» rest := by
  rw [Elixir.Pealist.Xml.Decode.«skip_ws/1».eq_1]
  simp only [ws_only_10, isMember_true_false_nil, guard_atom_false, bind, Except.bind]

private theorem skip_ws_text_10_9 (off rest : Lynx.Term) :
    Elixir.Pealist.Xml.Decode.«skip_ws/1» (.cons (.tuple #[.atom "text", bytesTerm #[10, 9], off]) rest) =
      Elixir.Pealist.Xml.Decode.«skip_ws/1» rest := by
  rw [Elixir.Pealist.Xml.Decode.«skip_ws/1».eq_1]
  simp only [ws_only_10_9, isMember_true_false_nil, guard_atom_false, bind, Except.bind]

private theorem skip_ws_open (name sc off rest : Lynx.Term) :
    Elixir.Pealist.Xml.Decode.«skip_ws/1» (.cons (.tuple #[.atom "open_tag", name, sc, off]) rest) =
      .ok (.cons (.tuple #[.atom "open_tag", name, sc, off]) rest) := by
  rw [Elixir.Pealist.Xml.Decode.«skip_ws/1».eq_def]; rfl

private theorem skip_ws_close (name off rest : Lynx.Term) :
    Elixir.Pealist.Xml.Decode.«skip_ws/1» (.cons (.tuple #[.atom "close_tag", name, off]) rest) =
      .ok (.cons (.tuple #[.atom "close_tag", name, off]) rest) := by
  rw [Elixir.Pealist.Xml.Decode.«skip_ws/1».eq_def]; rfl

private theorem skip_ws_nil :
    Elixir.Pealist.Xml.Decode.«skip_ws/1» .nil = .ok .nil := by
  rw [Elixir.Pealist.Xml.Decode.«skip_ws/1».eq_def]; rfl

private theorem collect_text_single (bytes s tag rest o1 o2 : Lynx.Term)
    (hiolist : Erlang.erlang.«iolist_to_binary/1» (.cons s .nil) = .ok s) :
    Elixir.Pealist.Xml.Decode.«collect_text/3» bytes
      (.cons (.tuple #[.atom "text", s, o1]) (.cons (.tuple #[.atom "close_tag", tag, o2]) rest))
      tag =
    .ok (.tuple #[.atom "ok", s, rest]) := by
  have h1 : Elixir.Pealist.Xml.Decode.«collect_text/4» bytes
      (.cons (.tuple #[.atom "text", s, o1]) (.cons (.tuple #[.atom "close_tag", tag, o2]) rest))
      tag .nil =
      Elixir.Pealist.Xml.Decode.«collect_text/4» bytes
        (.cons (.tuple #[.atom "close_tag", tag, o2]) rest) tag (.cons s .nil) := rfl
  rw [Elixir.Pealist.Xml.Decode.«collect_text/3», h1]
  rw [Elixir.Pealist.Xml.Decode.«collect_text/4».eq_def]
  simp
  have hrev : Erlang.lists.«reverse/1» (.cons s .nil) = .ok (.cons s .nil) := rfl
  simp only [hrev, hiolist, bind, Except.bind]

private theorem parse_value_string_tok (bytes s rest o1 o2 o3 o4 : Lynx.Term)
    (depth nodes : Nat) (hn : 0 < nodes)
    (hiolist : Erlang.erlang.«iolist_to_binary/1» (.cons s .nil) = .ok s) :
    Elixir.Pealist.Xml.Decode.«parse_value/5» bytes
      (.cons (.tuple #[.atom "text", bytesTerm #[10, 9], o1])
        (.cons (.tuple #[.atom "open_tag", bytesTerm [115, 116, 114, 105, 110, 103].toArray, .atom "false", o2])
          (.cons (.tuple #[.atom "text", s, o3])
            (.cons (.tuple #[.atom "close_tag", bytesTerm [115, 116, 114, 105, 110, 103].toArray, o4]) rest))))
      defaultDecodeOpts (.integer depth) (.integer nodes) =
    .ok (.tuple #[.atom "ok", s, rest, .integer ((nodes - 1 : Nat) : Int)]) := by
  rw [Elixir.Pealist.Xml.Decode.«parse_value/5».eq_def]
  have hle0 : Erlang.erlang.«=</2» (.integer nodes) (.integer 0) = .ok (.atom "false") := by
    simp; omega
  have hsub1 : Erlang.erlang.«-/2» (.integer nodes) (.integer 1) = .ok (.integer ((nodes - 1 : Nat) : Int)) := by
    simp; omega
  simp only [hle0, guard_atom_false, hsub1, skip_ws_text_10_9, skip_ws_open, bind, Except.bind]
  rw [Elixir.Pealist.Xml.Decode.«parse_open/8».eq_def]
  have hcol := collect_text_single bytes s (bytesTerm [115, 116, 114, 105, 110, 103].toArray) rest o3 o4 hiolist
  change (do
    let res ← Elixir.Pealist.Xml.Decode.«collect_text/3» bytes
      (.cons (.tuple #[.atom "text", s, o3])
        (.cons (.tuple #[.atom "close_tag", bytesTerm [115, 116, 114, 105, 110, 103].toArray, o4]) rest))
      (bytesTerm [115, 116, 114, 105, 110, 103].toArray)
    match res with
    | Lynx.Term.tuple ⟨[Lynx.Term.atom "ok", str, rest2]⟩ =>
      pure (Lynx.Term.tuple #[Lynx.Term.atom "ok", str, rest2, .integer ((nodes - 1 : Nat) : Int)])
    | other => pure other) = _
  rw [hcol]
  rfl

private theorem parse_value_int_zero_tok (bytes rest o1 o2 o3 o4 : Lynx.Term)
    (depth nodes : Nat) (hn : 0 < nodes) :
    Elixir.Pealist.Xml.Decode.«parse_value/5» bytes
      (.cons (.tuple #[.atom "text", bytesTerm #[10, 9], o1])
        (.cons (.tuple #[.atom "open_tag", bytesTerm [105, 110, 116, 101, 103, 101, 114].toArray, .atom "false", o2])
          (.cons (.tuple #[.atom "text", bytesTerm #[48], o3])
            (.cons (.tuple #[.atom "close_tag", bytesTerm [105, 110, 116, 101, 103, 101, 114].toArray, o4]) rest))))
      defaultDecodeOpts (.integer depth) (.integer nodes) =
    .ok (.tuple #[.atom "ok", .integer 0, rest, .integer ((nodes - 1 : Nat) : Int)]) := by
  rw [Elixir.Pealist.Xml.Decode.«parse_value/5».eq_def]
  have hle0 : Erlang.erlang.«=</2» (.integer nodes) (.integer 0) = .ok (.atom "false") := by
    simp; omega
  have hsub1 : Erlang.erlang.«-/2» (.integer nodes) (.integer 1) = .ok (.integer ((nodes - 1 : Nat) : Int)) := by
    simp; omega
  simp only [hle0, guard_atom_false, hsub1, skip_ws_text_10_9, skip_ws_open, bind, Except.bind]
  rw [Elixir.Pealist.Xml.Decode.«parse_open/8».eq_def]
  have hcol := collect_text_single bytes (bytesTerm #[48]) (bytesTerm [105, 110, 116, 101, 103, 101, 114].toArray) rest o3 o4 rfl
  have hint := parse_xml_int_zero o2
  change (do
    let res ← Elixir.Pealist.Xml.Decode.«collect_text/3» bytes
      (.cons (.tuple #[.atom "text", bytesTerm #[48], o3])
        (.cons (.tuple #[.atom "close_tag", bytesTerm [105, 110, 116, 101, 103, 101, 114].toArray, o4]) rest))
      (bytesTerm [105, 110, 116, 101, 103, 101, 114].toArray)
    match res with
    | Lynx.Term.tuple ⟨[Lynx.Term.atom "ok", text, rest2]⟩ => do
      let n ← Elixir.Pealist.Xml.Decode.«parse_xml_int/2» text o2
      match n with
      | Lynx.Term.tuple ⟨[Lynx.Term.atom "ok", v]⟩ =>
        pure (Lynx.Term.tuple #[Lynx.Term.atom "ok", v, rest2, .integer ((nodes - 1 : Nat) : Int)])
      | other => pure other
    | other => pure other) = _
  rw [hcol]
  simp only [bind, Except.bind]
  rw [hint]
  rfl

private theorem parse_dict_entry_msg (bytes rest acc o1 o2 o3 o4 o5 o6 o7 o8 : Lynx.Term)
    (depth nodes : Nat) (hn : 0 < nodes) :
    Elixir.Pealist.Xml.Decode.«parse_dict_entries/6» bytes
      (.cons (.tuple #[.atom "text", bytesTerm #[10, 9], o1])
        (.cons (.tuple #[.atom "open_tag", bytesTerm [107, 101, 121].toArray, .atom "false", o2])
          (.cons (.tuple #[.atom "text", bytesTerm kMsgBytes.toArray, o3])
            (.cons (.tuple #[.atom "close_tag", bytesTerm [107, 101, 121].toArray, o4])
              (.cons (.tuple #[.atom "text", bytesTerm #[10, 9], o5])
                (.cons (.tuple #[.atom "open_tag", bytesTerm [115, 116, 114, 105, 110, 103].toArray, .atom "false", o6])
                  (.cons (.tuple #[.atom "text", bytesTerm vResBytes.toArray, o7])
                    (.cons (.tuple #[.atom "close_tag", bytesTerm [115, 116, 114, 105, 110, 103].toArray, o8]) rest))))))))
      defaultDecodeOpts (.integer depth) (.integer nodes) acc =
    Elixir.Pealist.Xml.Decode.«parse_dict_entries/6» bytes rest defaultDecodeOpts
      (.integer depth) (.integer ((nodes - 1 : Nat) : Int))
      (.cons (.tuple #[bytesTerm kMsgBytes.toArray, bytesTerm vResBytes.toArray]) acc) := by
  rw [Elixir.Pealist.Xml.Decode.«parse_dict_entries/6».eq_def]
  simp only [skip_ws_text_10_9, skip_ws_open, bind, Except.bind]
  have hcol := collect_text_single bytes (bytesTerm kMsgBytes.toArray) (bytesTerm [107, 101, 121].toArray)
    (.cons (.tuple #[.atom "text", bytesTerm #[10, 9], o5])
      (.cons (.tuple #[.atom "open_tag", bytesTerm [115, 116, 114, 105, 110, 103].toArray, .atom "false", o6])
        (.cons (.tuple #[.atom "text", bytesTerm vResBytes.toArray, o7])
          (.cons (.tuple #[.atom "close_tag", bytesTerm [115, 116, 114, 105, 110, 103].toArray, o8]) rest))))
    o3 o4 rfl
  have hval := parse_value_string_tok bytes (bytesTerm vResBytes.toArray) rest o5 o6 o7 o8 depth nodes hn rfl
  simp only [bytesTerm] at hcol hval ⊢
  simp only [hcol, hval]

private theorem parse_dict_entry_num (bytes rest acc o1 o2 o3 o4 o5 o6 o7 o8 : Lynx.Term)
    (depth nodes : Nat) (hn : 0 < nodes) :
    Elixir.Pealist.Xml.Decode.«parse_dict_entries/6» bytes
      (.cons (.tuple #[.atom "text", bytesTerm #[10, 9], o1])
        (.cons (.tuple #[.atom "open_tag", bytesTerm [107, 101, 121].toArray, .atom "false", o2])
          (.cons (.tuple #[.atom "text", bytesTerm kNumBytes.toArray, o3])
            (.cons (.tuple #[.atom "close_tag", bytesTerm [107, 101, 121].toArray, o4])
              (.cons (.tuple #[.atom "text", bytesTerm #[10, 9], o5])
                (.cons (.tuple #[.atom "open_tag", bytesTerm [105, 110, 116, 101, 103, 101, 114].toArray, .atom "false", o6])
                  (.cons (.tuple #[.atom "text", bytesTerm #[48], o7])
                    (.cons (.tuple #[.atom "close_tag", bytesTerm [105, 110, 116, 101, 103, 101, 114].toArray, o8]) rest))))))))
      defaultDecodeOpts (.integer depth) (.integer nodes) acc =
    Elixir.Pealist.Xml.Decode.«parse_dict_entries/6» bytes rest defaultDecodeOpts
      (.integer depth) (.integer ((nodes - 1 : Nat) : Int))
      (.cons (.tuple #[bytesTerm kNumBytes.toArray, .integer 0]) acc) := by
  rw [Elixir.Pealist.Xml.Decode.«parse_dict_entries/6».eq_def]
  simp only [skip_ws_text_10_9, skip_ws_open, bind, Except.bind]
  have hcol := collect_text_single bytes (bytesTerm kNumBytes.toArray) (bytesTerm [107, 101, 121].toArray)
    (.cons (.tuple #[.atom "text", bytesTerm #[10, 9], o5])
      (.cons (.tuple #[.atom "open_tag", bytesTerm [105, 110, 116, 101, 103, 101, 114].toArray, .atom "false", o6])
        (.cons (.tuple #[.atom "text", bytesTerm #[48], o7])
          (.cons (.tuple #[.atom "close_tag", bytesTerm [105, 110, 116, 101, 103, 101, 114].toArray, o8]) rest))))
    o3 o4 rfl
  have hval := parse_value_int_zero_tok bytes rest o5 o6 o7 o8 depth nodes hn
  simp only [bytesTerm] at hcol hval ⊢
  simp only [hcol, hval]

private theorem parse_dict_close (bytes rest acc o1 o2 : Lynx.Term) (depth nodes : Lynx.Term) :
    Elixir.Pealist.Xml.Decode.«parse_dict_entries/6» bytes
      (.cons (.tuple #[.atom "text", bytesTerm #[10], o1])
        (.cons (.tuple #[.atom "close_tag", bytesTerm [100, 105, 99, 116].toArray, o2]) rest))
      defaultDecodeOpts depth nodes acc =
    (do
      let rev ← Erlang.lists.«reverse/1» acc
      pure (.tuple #[.atom "ok", rev, rest, nodes])) := by
  rw [Elixir.Pealist.Xml.Decode.«parse_dict_entries/6».eq_def]
  simp only [skip_ws_text_10, skip_ws_close, bind, Except.bind]
  rfl

private def xmlHeaderNoNl : List UInt8 :=
  [60, 63, 120, 109, 108, 32, 118, 101, 114, 115, 105, 111, 110, 61, 34, 49, 46, 48, 34, 32,
   101, 110, 99, 111, 100, 105, 110, 103, 61, 34, 85, 84, 70, 45, 56, 34, 63, 62, 10, 60, 33,
   68, 79, 67, 84, 89, 80, 69, 32, 112, 108, 105, 115, 116, 32, 80, 85, 66, 76, 73, 67, 32,
   34, 45, 47, 47, 65, 112, 112, 108, 101, 47, 47, 68, 84, 68, 32, 80, 76, 73, 83, 84, 32, 49,
   46, 48, 47, 47, 69, 78, 34, 32, 34, 104, 116, 116, 112, 58, 47, 47, 119, 119, 119, 46, 97,
   112, 112, 108, 101, 46, 99, 111, 109, 47, 68, 84, 68, 115, 47, 80, 114, 111, 112, 101, 114,
   116, 121, 76, 105, 115, 116, 45, 49, 46, 48, 46, 100, 116, 100, 34, 62, 10, 60, 112, 108,
   105, 115, 116, 32, 118, 101, 114, 115, 105, 111, 110, 61, 34, 49, 46, 48, 34, 62, 10, 60,
   100, 105, 99, 116, 62]

private def xmlEntryMsgNoNl : List UInt8 :=
  [9, 60, 107, 101, 121, 62, 77, 101, 115, 115, 97, 103, 101, 84, 121, 112, 101, 60, 47, 107,
   101, 121, 62, 10, 9, 60, 115, 116, 114, 105, 110, 103, 62, 82, 101, 115, 117, 108, 116, 60,
   47, 115, 116, 114, 105, 110, 103, 62]

private def xmlEntryNumNoNl : List UInt8 :=
  [9, 60, 107, 101, 121, 62, 78, 117, 109, 98, 101, 114, 60, 47, 107, 101, 121, 62, 10, 9, 60,
   105, 110, 116, 101, 103, 101, 114, 62, 48, 60, 47, 105, 110, 116, 101, 103, 101, 114, 62]

private def xml1Bytes : List UInt8 :=
  xmlHeaderBytes ++ xmlEntryMsgBytes ++ xmlEntryNumBytes ++ xmlFooterBytes

private def xml2Bytes : List UInt8 :=
  xmlHeaderBytes ++ xmlEntryNumBytes ++ xmlEntryMsgBytes ++ xmlFooterBytes

private def resultPayloadRev : Lynx.Term :=
  .map [(bytesTerm kNumBytes.toArray, .integer 0),
        (bytesTerm kMsgBytes.toArray, bytesTerm vResBytes.toArray)]

private theorem detect_format_xml_header (rest : List UInt8) :
    Elixir.Pealist.«detect_format/1» (bytesTerm (xmlHeaderBytes ++ rest).toArray) =
      .ok (.atom "xml") := by
  have hprefix : xmlHeaderBytes ++ rest = 60 :: 63 :: 120 :: 109 :: 108 :: 32 :: 118 :: 101 ::
      ([114, 115, 105, 111, 110, 61, 34, 49, 46, 48, 34, 32, 101, 110, 99, 111, 100, 105, 110,
        103, 61, 34, 85, 84, 70, 45, 56, 34, 63, 62, 10, 60, 33, 68, 79, 67, 84, 89, 80, 69, 32,
        112, 108, 105, 115, 116, 32, 80, 85, 66, 76, 73, 67, 32, 34, 45, 47, 47, 65, 112, 112,
        108, 101, 47, 47, 68, 84, 68, 32, 80, 76, 73, 83, 84, 32, 49, 46, 48, 47, 47, 69, 78,
        34, 32, 34, 104, 116, 116, 112, 58, 47, 47, 119, 119, 119, 46, 97, 112, 112, 108, 101,
        46, 99, 111, 109, 47, 68, 84, 68, 115, 47, 80, 114, 111, 112, 101, 114, 116, 121, 76,
        105, 115, 116, 45, 49, 46, 48, 46, 100, 116, 100, 34, 62, 10, 60, 112, 108, 105, 115,
        116, 32, 118, 101, 114, 115, 105, 111, 110, 61, 34, 49, 46, 48, 34, 62, 10, 60, 100,
        105, 99, 116, 62, 10] ++ rest) := rfl
  have hm64 := matchInteger_64 60 63 120 109 108 32 118 101
    ([114, 115, 105, 111, 110, 61, 34, 49, 46, 48, 34, 32, 101, 110, 99, 111, 100, 105, 110,
      103, 61, 34, 85, 84, 70, 45, 56, 34, 63, 62, 10, 60, 33, 68, 79, 67, 84, 89, 80, 69, 32,
      112, 108, 105, 115, 116, 32, 80, 85, 66, 76, 73, 67, 32, 34, 45, 47, 47, 65, 112, 112,
      108, 101, 47, 47, 68, 84, 68, 32, 80, 76, 73, 83, 84, 32, 49, 46, 48, 47, 47, 69, 78,
      34, 32, 34, 104, 116, 116, 112, 58, 47, 47, 119, 119, 119, 46, 97, 112, 112, 108, 101,
      46, 99, 111, 109, 47, 68, 84, 68, 115, 47, 80, 114, 111, 112, 101, 114, 116, 121, 76,
      105, 115, 116, 45, 49, 46, 48, 46, 100, 116, 100, 34, 62, 10, 60, 112, 108, 105, 115,
      116, 32, 118, 101, 114, 115, 105, 111, 110, 61, 34, 49, 46, 48, 34, 62, 10, 60, 100,
      105, 99, 116, 62, 10] ++ rest)
  have hval : ((((((((60 : UInt8).toNat * 256 + (63 : UInt8).toNat) * 256 + (120 : UInt8).toNat) * 256 +
      (109 : UInt8).toNat) * 256 + (108 : UInt8).toNat) * 256 + (32 : UInt8).toNat) * 256 +
      (118 : UInt8).toNat) * 256 + (101 : UInt8).toNat : Nat) = 4341320977169282661 := rfl
  rw [hval] at hm64
  dsimp only [bytesTerm] at hm64 ⊢
  rw [Elixir.Pealist.«detect_format/1», hprefix, hm64]
  simp only [Lynx.Term.Bitstring.extract_some]
  rfl

private theorem expect_plist_open_ok (bytes off rest : Lynx.Term) :
    Elixir.Pealist.Xml.Decode.«expect_plist_open/2» bytes
      (.cons (.tuple #[.atom "open_tag", bytesTerm [112, 108, 105, 115, 116].toArray, .atom "false", off]) rest) =
      .ok (.tuple #[.atom "ok", rest]) := rfl

private theorem expect_plist_close_ok (bytes off rest : Lynx.Term) :
    Elixir.Pealist.Xml.Decode.«expect_plist_close/2» bytes
      (.cons (.tuple #[.atom "close_tag", bytesTerm [112, 108, 105, 115, 116].toArray, off]) rest) =
      .ok (.tuple #[.atom "ok", rest]) := rfl

private theorem expect_eof_ok (bytes : Lynx.Term) :
    Elixir.Pealist.Xml.Decode.«expect_eof/2» bytes .nil = .ok (.atom "ok") := rfl

set_option maxRecDepth 2000 in
private theorem xmlHeaderBytes_eq : xmlHeaderBytes = xmlHeaderNoNl ++ [10] := rfl
private theorem xmlEntryMsgBytes_eq : xmlEntryMsgBytes = xmlEntryMsgNoNl ++ [10] := rfl
private theorem xmlEntryNumBytes_eq : xmlEntryNumBytes = xmlEntryNumNoNl ++ [10] := rfl
set_option maxRecDepth 2000 in
private theorem xmlHeaderNoNl_len : xmlHeaderNoNl.length = 170 := rfl
private theorem xmlEntryMsgNoNl_len : xmlEntryMsgNoNl.length = 48 := rfl
private theorem xmlEntryNumNoNl_len : xmlEntryNumNoNl.length = 40 := rfl
set_option maxRecDepth 2000 in
private theorem xmlHeaderBytes_len : xmlHeaderBytes.length = 171 := rfl
private theorem xmlEntryMsgBytes_len : xmlEntryMsgBytes.length = 49 := rfl
private theorem xmlEntryNumBytes_len : xmlEntryNumBytes.length = 41 := rfl
private theorem xmlFooterBytes_len : xmlFooterBytes.length = 17 := rfl

private theorem parse_open_dict_256 (bytes off rest : Lynx.Term) :
    Elixir.Pealist.Xml.Decode.«parse_open/8» bytes (bytesTerm [100, 105, 99, 116].toArray)
      (.atom "false") off rest defaultDecodeOpts (.integer 256) (.integer ((999999 : Nat) : Int)) =
    (do
      let res ← Elixir.Pealist.Xml.Decode.«parse_dict_entries/6» bytes rest defaultDecodeOpts
        (.integer ((255 : Nat) : Int)) (.integer ((999999 : Nat) : Int)) .nil
      match res with
      | Lynx.Term.tuple ⟨[Lynx.Term.atom "ok", entries, rem_toks, nodes_after]⟩ => do
        let norm ← Elixir.Pealist.Dict.«normalize_entries/2» entries (.atom "last_wins")
        match norm with
        | Lynx.Term.tuple ⟨[Lynx.Term.atom "ok", nentries]⟩ => do
          let d ← Elixir.Pealist.Xml.Decode.«finalize_dict/2» nentries defaultDecodeOpts
          pure (Lynx.Term.tuple #[Lynx.Term.atom "ok", d, rem_toks, nodes_after])
        | other => pure other
      | other => pure other) := by
  rw [Elixir.Pealist.Xml.Decode.«parse_open/8».eq_def]
  rfl

private theorem result_decode_xml_1 :
    Elixir.Pealist.«decode/1» (bytesTerm xml1Bytes.toArray) =
      .ok (.tuple #[.atom "ok", resultPayload]) := by
  have hdet : Elixir.Pealist.«detect_format/1» (bytesTerm xml1Bytes.toArray) = .ok (.atom "xml") := by
    have heq : xml1Bytes = xmlHeaderBytes ++ (xmlEntryMsgBytes ++ xmlEntryNumBytes ++ xmlFooterBytes) := by
      simp only [xml1Bytes, List.append_assoc]
    rw [heq]; exact detect_format_xml_header _
  have htok : Elixir.Pealist.Xml.Lexer.«tokenize/1» (bytesTerm xml1Bytes.toArray) =
      .ok (.tuple #[.atom "ok", .list [
        .tuple #[.atom "text", bytesTerm #[10], .integer 38],
        .tuple #[.atom "text", bytesTerm #[10], .integer 141],
        .tuple #[.atom "open_tag", bytesTerm [112, 108, 105, 115, 116].toArray, .atom "false", .integer 142],
        .tuple #[.atom "text", bytesTerm #[10], .integer 163],
        .tuple #[.atom "open_tag", bytesTerm [100, 105, 99, 116].toArray, .atom "false", .integer 164],
        .tuple #[.atom "text", bytesTerm #[10, 9], .integer 170],
        .tuple #[.atom "open_tag", bytesTerm [107, 101, 121].toArray, .atom "false", .integer 172],
        .tuple #[.atom "text", bytesTerm kMsgBytes.toArray, .integer 177],
        .tuple #[.atom "close_tag", bytesTerm [107, 101, 121].toArray, .integer 188],
        .tuple #[.atom "text", bytesTerm #[10, 9], .integer 194],
        .tuple #[.atom "open_tag", bytesTerm [115, 116, 114, 105, 110, 103].toArray, .atom "false", .integer 196],
        .tuple #[.atom "text", bytesTerm vResBytes.toArray, .integer 204],
        .tuple #[.atom "close_tag", bytesTerm [115, 116, 114, 105, 110, 103].toArray, .integer 210],
        .tuple #[.atom "text", bytesTerm #[10, 9], .integer 219],
        .tuple #[.atom "open_tag", bytesTerm [107, 101, 121].toArray, .atom "false", .integer 221],
        .tuple #[.atom "text", bytesTerm kNumBytes.toArray, .integer 226],
        .tuple #[.atom "close_tag", bytesTerm [107, 101, 121].toArray, .integer 232],
        .tuple #[.atom "text", bytesTerm #[10, 9], .integer 238],
        .tuple #[.atom "open_tag", bytesTerm [105, 110, 116, 101, 103, 101, 114].toArray, .atom "false", .integer 240],
        .tuple #[.atom "text", bytesTerm #[48], .integer 249],
        .tuple #[.atom "close_tag", bytesTerm [105, 110, 116, 101, 103, 101, 114].toArray, .integer 250],
        .tuple #[.atom "text", bytesTerm #[10], .integer 260],
        .tuple #[.atom "close_tag", bytesTerm [100, 105, 99, 116].toArray, .integer 261],
        .tuple #[.atom "text", bytesTerm #[10], .integer 268],
        .tuple #[.atom "close_tag", bytesTerm [112, 108, 105, 115, 116].toArray, .integer 269],
        .tuple #[.atom "text", bytesTerm #[10], .integer 277]
      ]]) := by
    let seen170 := xmlHeaderNoNl
    let seen219 := seen170 ++ (10 :: xmlEntryMsgNoNl)
    let seen260 := seen219 ++ (10 :: xmlEntryNumNoNl)
    have h0 : xml1Bytes = xmlHeaderBytes ++ (xmlEntryMsgBytes ++ (xmlEntryNumBytes ++ xmlFooterBytes)) := by
      simp only [xml1Bytes, List.append_assoc]
    have h1 : xmlHeaderBytes ++ (xmlEntryMsgBytes ++ (xmlEntryNumBytes ++ xmlFooterBytes)) =
        seen170 ++ 10 :: xmlEntryMsgBytes ++ (xmlEntryNumBytes ++ xmlFooterBytes) := by
      simp only [seen170, xmlHeaderBytes_eq, List.append_assoc, List.cons_append, List.nil_append]
    have h1r : 10 :: (xmlEntryMsgBytes ++ (xmlEntryNumBytes ++ xmlFooterBytes)) =
        10 :: xmlEntryMsgBytes ++ (xmlEntryNumBytes ++ xmlFooterBytes) := rfl
    have h2 : seen170 ++ 10 :: xmlEntryMsgBytes ++ (xmlEntryNumBytes ++ xmlFooterBytes) =
        seen219 ++ 10 :: xmlEntryNumBytes ++ xmlFooterBytes := by
      simp only [seen219, xmlEntryMsgBytes_eq, List.append_assoc, List.cons_append, List.nil_append]
    have h2r : 10 :: (xmlEntryNumBytes ++ xmlFooterBytes) = 10 :: xmlEntryNumBytes ++ xmlFooterBytes := rfl
    have h3 : seen219 ++ 10 :: xmlEntryNumBytes ++ xmlFooterBytes = seen260 ++ 10 :: xmlFooterBytes := by
      simp only [seen260, xmlEntryNumBytes_eq, List.append_assoc, List.cons_append, List.nil_append]
    have hl170 : seen170.length = 170 := xmlHeaderNoNl_len
    have hl219 : seen219.length = 219 := by
      simp only [seen219, List.length_append, List.length_cons, hl170, xmlEntryMsgNoNl_len]
    have hl260 : seen260.length = 260 := by
      simp only [seen260, List.length_append, List.length_cons, hl219, xmlEntryNumNoNl_len]
    rw [h0, lex_header _, h1, h1r, show (170 : Int) = (seen170.length : Int) from by rw [hl170]; rfl]
    rw [lex_entry_msg seen170 (xmlEntryNumBytes ++ xmlFooterBytes) _]
    rw [hl170, h2, h2r, show (170 + 49 : Nat) = seen219.length from hl219.symm]
    rw [lex_entry_num seen219 xmlFooterBytes _]
    rw [hl219, h3, show (219 + 41 : Nat) = seen260.length from hl260.symm]
    rw [lex_footer seen260 _]
    rw [hl260]
    rfl
  dsimp only [Elixir.Pealist.«decode/1», Elixir.Pealist.«decode/2», bytesTerm]
  have hopt : Elixir.Pealist.«to_decode_options/1» .nil = .ok defaultDecodeOpts := rfl
  simp only [bytesTerm] at hdet
  change Elixir.Pealist.Xml.Lexer.«tokenize/1» (Lynx.Term.bitstring ⟨xml1Bytes.toArray⟩ 0 _) = _ at htok
  simp only [hopt, hdet, bind, Except.bind]
  rw [Elixir.Pealist.Xml.Decode.«decode/2»]
  have hgk_s : Lynx.Term.getMapKeys [.atom "__struct__"] defaultDecodeOpts =
      [.atom "Elixir.Pealist.DecodeOptions"] := rfl
  have hgk_d : Lynx.Term.getMapKeys [.atom "max_depth"] defaultDecodeOpts = [.integer 256] := rfl
  have hgk_n : Lynx.Term.getMapKeys [.atom "max_nodes"] defaultDecodeOpts = [.integer 1000000] := rfl
  simp only [hgk_s, hgk_d, hgk_n, htok, Lynx.Term.list, bind, Except.bind, pure, Except.pure,
    skip_ws_text_10, skip_ws_open, expect_plist_open_ok]
  rw [Elixir.Pealist.Xml.Decode.«parse_value/5».eq_def]
  have hle0 : Erlang.erlang.«=</2» (.integer 1000000) (.integer 0) = .ok (.atom "false") := rfl
  have hsub1 : Erlang.erlang.«-/2» (.integer 1000000) (.integer 1) = .ok (.integer ((999999 : Nat) : Int)) := rfl
  simp only [hle0, guard_atom_false, hsub1, skip_ws_text_10, skip_ws_open, bind, Except.bind]
  rw [parse_open_dict_256]
  have he1 := parse_dict_entry_msg (bytesTerm xml1Bytes.toArray)
    (.cons (.tuple #[.atom "text", bytesTerm #[10, 9], .integer 219])
      (.cons (.tuple #[.atom "open_tag", bytesTerm [107, 101, 121].toArray, .atom "false", .integer 221])
        (.cons (.tuple #[.atom "text", bytesTerm kNumBytes.toArray, .integer 226])
          (.cons (.tuple #[.atom "close_tag", bytesTerm [107, 101, 121].toArray, .integer 232])
            (.cons (.tuple #[.atom "text", bytesTerm #[10, 9], .integer 238])
              (.cons (.tuple #[.atom "open_tag", bytesTerm [105, 110, 116, 101, 103, 101, 114].toArray, .atom "false", .integer 240])
                (.cons (.tuple #[.atom "text", bytesTerm #[48], .integer 249])
                  (.cons (.tuple #[.atom "close_tag", bytesTerm [105, 110, 116, 101, 103, 101, 114].toArray, .integer 250])
                    (.cons (.tuple #[.atom "text", bytesTerm #[10], .integer 260])
                      (.cons (.tuple #[.atom "close_tag", bytesTerm [100, 105, 99, 116].toArray, .integer 261])
                        (.cons (.tuple #[.atom "text", bytesTerm #[10], .integer 268])
                          (.cons (.tuple #[.atom "close_tag", bytesTerm [112, 108, 105, 115, 116].toArray, .integer 269])
                            (.cons (.tuple #[.atom "text", bytesTerm #[10], .integer 277]) .nil)))))))))))))
    .nil (.integer 170) (.integer 172) (.integer 177) (.integer 188)
    (.integer 194) (.integer 196) (.integer 204) (.integer 210) 255 999999 (by omega)
  have he2 := parse_dict_entry_num (bytesTerm xml1Bytes.toArray)
    (.cons (.tuple #[.atom "text", bytesTerm #[10], .integer 260])
      (.cons (.tuple #[.atom "close_tag", bytesTerm [100, 105, 99, 116].toArray, .integer 261])
        (.cons (.tuple #[.atom "text", bytesTerm #[10], .integer 268])
          (.cons (.tuple #[.atom "close_tag", bytesTerm [112, 108, 105, 115, 116].toArray, .integer 269])
            (.cons (.tuple #[.atom "text", bytesTerm #[10], .integer 277]) .nil)))))
    (.cons (.tuple #[bytesTerm kMsgBytes.toArray, bytesTerm vResBytes.toArray]) .nil)
    (.integer 219) (.integer 221) (.integer 226) (.integer 232)
    (.integer 238) (.integer 240) (.integer 249) (.integer 250) 255 999998 (by omega)
  have hcl := parse_dict_close (bytesTerm xml1Bytes.toArray)
    (.cons (.tuple #[.atom "text", bytesTerm #[10], .integer 268])
      (.cons (.tuple #[.atom "close_tag", bytesTerm [112, 108, 105, 115, 116].toArray, .integer 269])
        (.cons (.tuple #[.atom "text", bytesTerm #[10], .integer 277]) .nil)))
    (.cons (.tuple #[bytesTerm kNumBytes.toArray, .integer 0])
      (.cons (.tuple #[bytesTerm kMsgBytes.toArray, bytesTerm vResBytes.toArray]) .nil))
    (.integer 260) (.integer 261) (.integer ((255 : Nat) : Int)) (.integer ((999997 : Nat) : Int))
  change Elixir.Pealist.Xml.Decode.«parse_dict_entries/6» (Lynx.Term.bitstring ⟨xml1Bytes.toArray⟩ 0 _) _ _ _ _ _ = _ at he1
  rw [he1]
  rw [show (999999 - 1 : Nat) = 999998 from rfl, he2]
  rw [show (999998 - 1 : Nat) = 999997 from rfl, hcl]
  have hnorm : Elixir.Pealist.Dict.«normalize_entries/2»
      (.cons (.tuple #[bytesTerm kMsgBytes.toArray, bytesTerm vResBytes.toArray])
        (.cons (.tuple #[bytesTerm kNumBytes.toArray, .integer 0]) .nil))
      (.atom "last_wins") =
      .ok (.tuple #[.atom "ok",
        .cons (.tuple #[bytesTerm kMsgBytes.toArray, bytesTerm vResBytes.toArray])
          (.cons (.tuple #[bytesTerm kNumBytes.toArray, .integer 0]) .nil)]) := rfl
  have hfin : Elixir.Pealist.Xml.Decode.«finalize_dict/2»
      (.cons (.tuple #[bytesTerm kMsgBytes.toArray, bytesTerm vResBytes.toArray])
        (.cons (.tuple #[bytesTerm kNumBytes.toArray, .integer 0]) .nil))
      defaultDecodeOpts = .ok resultPayload := rfl
  have hrev2 : Erlang.lists.«reverse/1»
      (.cons (.tuple #[bytesTerm kNumBytes.toArray, .integer 0])
        (.cons (.tuple #[bytesTerm kMsgBytes.toArray, bytesTerm vResBytes.toArray]) .nil)) =
      .ok (.cons (.tuple #[bytesTerm kMsgBytes.toArray, bytesTerm vResBytes.toArray])
        (.cons (.tuple #[bytesTerm kNumBytes.toArray, .integer 0]) .nil)) := rfl
  simp only [hrev2, hnorm, hfin, skip_ws_text_10, skip_ws_close, skip_ws_nil,
    expect_plist_close_ok, expect_eof_ok, bind, Except.bind, pure, Except.pure]

private theorem result_decode_xml_2 :
    Elixir.Pealist.«decode/1» (bytesTerm xml2Bytes.toArray) =
      .ok (.tuple #[.atom "ok", resultPayloadRev]) := by
  have hdet : Elixir.Pealist.«detect_format/1» (bytesTerm xml2Bytes.toArray) = .ok (.atom "xml") := by
    have heq : xml2Bytes = xmlHeaderBytes ++ (xmlEntryNumBytes ++ xmlEntryMsgBytes ++ xmlFooterBytes) := by
      simp only [xml2Bytes, List.append_assoc]
    rw [heq]; exact detect_format_xml_header _
  have htok : Elixir.Pealist.Xml.Lexer.«tokenize/1» (bytesTerm xml2Bytes.toArray) =
      .ok (.tuple #[.atom "ok", .list [
        .tuple #[.atom "text", bytesTerm #[10], .integer 38],
        .tuple #[.atom "text", bytesTerm #[10], .integer 141],
        .tuple #[.atom "open_tag", bytesTerm [112, 108, 105, 115, 116].toArray, .atom "false", .integer 142],
        .tuple #[.atom "text", bytesTerm #[10], .integer 163],
        .tuple #[.atom "open_tag", bytesTerm [100, 105, 99, 116].toArray, .atom "false", .integer 164],
        .tuple #[.atom "text", bytesTerm #[10, 9], .integer 170],
        .tuple #[.atom "open_tag", bytesTerm [107, 101, 121].toArray, .atom "false", .integer 172],
        .tuple #[.atom "text", bytesTerm kNumBytes.toArray, .integer 177],
        .tuple #[.atom "close_tag", bytesTerm [107, 101, 121].toArray, .integer 183],
        .tuple #[.atom "text", bytesTerm #[10, 9], .integer 189],
        .tuple #[.atom "open_tag", bytesTerm [105, 110, 116, 101, 103, 101, 114].toArray, .atom "false", .integer 191],
        .tuple #[.atom "text", bytesTerm #[48], .integer 200],
        .tuple #[.atom "close_tag", bytesTerm [105, 110, 116, 101, 103, 101, 114].toArray, .integer 201],
        .tuple #[.atom "text", bytesTerm #[10, 9], .integer 211],
        .tuple #[.atom "open_tag", bytesTerm [107, 101, 121].toArray, .atom "false", .integer 213],
        .tuple #[.atom "text", bytesTerm kMsgBytes.toArray, .integer 218],
        .tuple #[.atom "close_tag", bytesTerm [107, 101, 121].toArray, .integer 229],
        .tuple #[.atom "text", bytesTerm #[10, 9], .integer 235],
        .tuple #[.atom "open_tag", bytesTerm [115, 116, 114, 105, 110, 103].toArray, .atom "false", .integer 237],
        .tuple #[.atom "text", bytesTerm vResBytes.toArray, .integer 245],
        .tuple #[.atom "close_tag", bytesTerm [115, 116, 114, 105, 110, 103].toArray, .integer 251],
        .tuple #[.atom "text", bytesTerm #[10], .integer 260],
        .tuple #[.atom "close_tag", bytesTerm [100, 105, 99, 116].toArray, .integer 261],
        .tuple #[.atom "text", bytesTerm #[10], .integer 268],
        .tuple #[.atom "close_tag", bytesTerm [112, 108, 105, 115, 116].toArray, .integer 269],
        .tuple #[.atom "text", bytesTerm #[10], .integer 277]
      ]]) := by
    let seen170 := xmlHeaderNoNl
    let seen211 := seen170 ++ (10 :: xmlEntryNumNoNl)
    let seen260 := seen211 ++ (10 :: xmlEntryMsgNoNl)
    have h0 : xml2Bytes = xmlHeaderBytes ++ (xmlEntryNumBytes ++ (xmlEntryMsgBytes ++ xmlFooterBytes)) := by
      simp only [xml2Bytes, List.append_assoc]
    have h1 : xmlHeaderBytes ++ (xmlEntryNumBytes ++ (xmlEntryMsgBytes ++ xmlFooterBytes)) =
        seen170 ++ 10 :: xmlEntryNumBytes ++ (xmlEntryMsgBytes ++ xmlFooterBytes) := by
      simp only [seen170, xmlHeaderBytes_eq, List.append_assoc, List.cons_append, List.nil_append]
    have h1r : 10 :: (xmlEntryNumBytes ++ (xmlEntryMsgBytes ++ xmlFooterBytes)) =
        10 :: xmlEntryNumBytes ++ (xmlEntryMsgBytes ++ xmlFooterBytes) := rfl
    have h2 : seen170 ++ 10 :: xmlEntryNumBytes ++ (xmlEntryMsgBytes ++ xmlFooterBytes) =
        seen211 ++ 10 :: xmlEntryMsgBytes ++ xmlFooterBytes := by
      simp only [seen211, xmlEntryNumBytes_eq, List.append_assoc, List.cons_append, List.nil_append]
    have h2r : 10 :: (xmlEntryMsgBytes ++ xmlFooterBytes) = 10 :: xmlEntryMsgBytes ++ xmlFooterBytes := rfl
    have h3 : seen211 ++ 10 :: xmlEntryMsgBytes ++ xmlFooterBytes = seen260 ++ 10 :: xmlFooterBytes := by
      simp only [seen260, xmlEntryMsgBytes_eq, List.append_assoc, List.cons_append, List.nil_append]
    have hl170 : seen170.length = 170 := xmlHeaderNoNl_len
    have hl211 : seen211.length = 211 := by
      simp only [seen211, List.length_append, List.length_cons, hl170, xmlEntryNumNoNl_len]
    have hl260 : seen260.length = 260 := by
      simp only [seen260, List.length_append, List.length_cons, hl211, xmlEntryMsgNoNl_len]
    rw [h0, lex_header _, h1, h1r, show (170 : Int) = (seen170.length : Int) from by rw [hl170]; rfl]
    rw [lex_entry_num seen170 (xmlEntryMsgBytes ++ xmlFooterBytes) _]
    rw [hl170, h2, h2r, show (170 + 41 : Nat) = seen211.length from hl211.symm]
    rw [lex_entry_msg seen211 xmlFooterBytes _]
    rw [hl211, h3, show (211 + 49 : Nat) = seen260.length from hl260.symm]
    rw [lex_footer seen260 _]
    rw [hl260]
    rfl
  dsimp only [Elixir.Pealist.«decode/1», Elixir.Pealist.«decode/2», bytesTerm]
  have hopt : Elixir.Pealist.«to_decode_options/1» .nil = .ok defaultDecodeOpts := rfl
  simp only [bytesTerm] at hdet
  change Elixir.Pealist.Xml.Lexer.«tokenize/1» (Lynx.Term.bitstring ⟨xml2Bytes.toArray⟩ 0 _) = _ at htok
  simp only [hopt, hdet, bind, Except.bind]
  rw [Elixir.Pealist.Xml.Decode.«decode/2»]
  have hgk_s : Lynx.Term.getMapKeys [.atom "__struct__"] defaultDecodeOpts =
      [.atom "Elixir.Pealist.DecodeOptions"] := rfl
  have hgk_d : Lynx.Term.getMapKeys [.atom "max_depth"] defaultDecodeOpts = [.integer 256] := rfl
  have hgk_n : Lynx.Term.getMapKeys [.atom "max_nodes"] defaultDecodeOpts = [.integer 1000000] := rfl
  simp only [hgk_s, hgk_d, hgk_n, htok, Lynx.Term.list, bind, Except.bind, pure, Except.pure,
    skip_ws_text_10, skip_ws_open, expect_plist_open_ok]
  rw [Elixir.Pealist.Xml.Decode.«parse_value/5».eq_def]
  have hle0 : Erlang.erlang.«=</2» (.integer 1000000) (.integer 0) = .ok (.atom "false") := rfl
  have hsub1 : Erlang.erlang.«-/2» (.integer 1000000) (.integer 1) = .ok (.integer ((999999 : Nat) : Int)) := rfl
  simp only [hle0, guard_atom_false, hsub1, skip_ws_text_10, skip_ws_open, bind, Except.bind]
  rw [parse_open_dict_256]
  have he1 := parse_dict_entry_num (bytesTerm xml2Bytes.toArray)
    (.cons (.tuple #[.atom "text", bytesTerm #[10, 9], .integer 211])
      (.cons (.tuple #[.atom "open_tag", bytesTerm [107, 101, 121].toArray, .atom "false", .integer 213])
        (.cons (.tuple #[.atom "text", bytesTerm kMsgBytes.toArray, .integer 218])
          (.cons (.tuple #[.atom "close_tag", bytesTerm [107, 101, 121].toArray, .integer 229])
            (.cons (.tuple #[.atom "text", bytesTerm #[10, 9], .integer 235])
              (.cons (.tuple #[.atom "open_tag", bytesTerm [115, 116, 114, 105, 110, 103].toArray, .atom "false", .integer 237])
                (.cons (.tuple #[.atom "text", bytesTerm vResBytes.toArray, .integer 245])
                  (.cons (.tuple #[.atom "close_tag", bytesTerm [115, 116, 114, 105, 110, 103].toArray, .integer 251])
                    (.cons (.tuple #[.atom "text", bytesTerm #[10], .integer 260])
                      (.cons (.tuple #[.atom "close_tag", bytesTerm [100, 105, 99, 116].toArray, .integer 261])
                        (.cons (.tuple #[.atom "text", bytesTerm #[10], .integer 268])
                          (.cons (.tuple #[.atom "close_tag", bytesTerm [112, 108, 105, 115, 116].toArray, .integer 269])
                            (.cons (.tuple #[.atom "text", bytesTerm #[10], .integer 277]) .nil)))))))))))))
    .nil (.integer 170) (.integer 172) (.integer 177) (.integer 183)
    (.integer 189) (.integer 191) (.integer 200) (.integer 201) 255 999999 (by omega)
  have he2 := parse_dict_entry_msg (bytesTerm xml2Bytes.toArray)
    (.cons (.tuple #[.atom "text", bytesTerm #[10], .integer 260])
      (.cons (.tuple #[.atom "close_tag", bytesTerm [100, 105, 99, 116].toArray, .integer 261])
        (.cons (.tuple #[.atom "text", bytesTerm #[10], .integer 268])
          (.cons (.tuple #[.atom "close_tag", bytesTerm [112, 108, 105, 115, 116].toArray, .integer 269])
            (.cons (.tuple #[.atom "text", bytesTerm #[10], .integer 277]) .nil)))))
    (.cons (.tuple #[bytesTerm kNumBytes.toArray, .integer 0]) .nil)
    (.integer 211) (.integer 213) (.integer 218) (.integer 229)
    (.integer 235) (.integer 237) (.integer 245) (.integer 251) 255 999998 (by omega)
  have hcl := parse_dict_close (bytesTerm xml2Bytes.toArray)
    (.cons (.tuple #[.atom "text", bytesTerm #[10], .integer 268])
      (.cons (.tuple #[.atom "close_tag", bytesTerm [112, 108, 105, 115, 116].toArray, .integer 269])
        (.cons (.tuple #[.atom "text", bytesTerm #[10], .integer 277]) .nil)))
    (.cons (.tuple #[bytesTerm kMsgBytes.toArray, bytesTerm vResBytes.toArray])
      (.cons (.tuple #[bytesTerm kNumBytes.toArray, .integer 0]) .nil))
    (.integer 260) (.integer 261) (.integer ((255 : Nat) : Int)) (.integer ((999997 : Nat) : Int))
  change Elixir.Pealist.Xml.Decode.«parse_dict_entries/6» (Lynx.Term.bitstring ⟨xml2Bytes.toArray⟩ 0 _) _ _ _ _ _ = _ at he1
  rw [he1]
  rw [show (999999 - 1 : Nat) = 999998 from rfl, he2]
  rw [show (999998 - 1 : Nat) = 999997 from rfl, hcl]
  have hnorm : Elixir.Pealist.Dict.«normalize_entries/2»
      (.cons (.tuple #[bytesTerm kNumBytes.toArray, .integer 0])
        (.cons (.tuple #[bytesTerm kMsgBytes.toArray, bytesTerm vResBytes.toArray]) .nil))
      (.atom "last_wins") =
      .ok (.tuple #[.atom "ok",
        .cons (.tuple #[bytesTerm kNumBytes.toArray, .integer 0])
          (.cons (.tuple #[bytesTerm kMsgBytes.toArray, bytesTerm vResBytes.toArray]) .nil)]) := rfl
  have hfin : Elixir.Pealist.Xml.Decode.«finalize_dict/2»
      (.cons (.tuple #[bytesTerm kNumBytes.toArray, .integer 0])
        (.cons (.tuple #[bytesTerm kMsgBytes.toArray, bytesTerm vResBytes.toArray]) .nil))
      defaultDecodeOpts = .ok resultPayloadRev := rfl
  have hrev2 : Erlang.lists.«reverse/1»
      (.cons (.tuple #[bytesTerm kMsgBytes.toArray, bytesTerm vResBytes.toArray])
        (.cons (.tuple #[bytesTerm kNumBytes.toArray, .integer 0]) .nil)) =
      .ok (.cons (.tuple #[bytesTerm kNumBytes.toArray, .integer 0])
        (.cons (.tuple #[bytesTerm kMsgBytes.toArray, bytesTerm vResBytes.toArray]) .nil)) := rfl
  simp only [hrev2, hnorm, hfin, skip_ws_text_10, skip_ws_close, skip_ws_nil,
    expect_plist_close_ok, expect_eof_ok, bind, Except.bind, pure, Except.pure]

theorem mux_frame_plist_result_roundtrip {funTable} (tag : Lynx.Term)
    (requires :
      Elixir.Cordial.WireLawsTest.«mux_frame_plist_result_roundtrip:requires/1» tag =
        Except.ok Lynx.Term.true) :
    ∃ bound : Nat,
      ∀ depth : Nat,
        bound ≤ depth →
          Lynx.apply Elixir.Cordial.WireLawsTest.«mux_frame_plist_result_roundtrip:ensures/1»
            funTable depth tag = Except.ok Lynx.Term.true := by
  have hreq : ∃ bound : Nat,
      ∀ depth : Nat,
        bound ≤ depth →
          Lynx.apply Elixir.Cordial.WireLawsTest.«mux_frame_plist_roundtrip:requires/2»
            funTable depth tag resultPayload = Except.ok Lynx.Term.true := by
    refine ⟨8, fun depth hdepth => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, depth = k + 8 := ⟨depth - 8, by omega⟩
    simp only [Lynx.apply, Elixir.Cordial.WireLawsTest.«mux_frame_plist_roundtrip:requires/2»]
    have htag : Lynx.Except.andAlso
        (Lynx.Except.andAlso (Erlang.erlang.«is_integer/1» tag)
          (Erlang.erlang.«>=/2» tag (.integer 0)))
        (Erlang.erlang.«=</2» tag (.integer 4294967295)) = .ok (.atom "true") := requires
    rw [htag]
    have hand : ∀ e : Except Lynx.Exception Lynx.Term,
        Lynx.Except.andAlso (.ok (.atom "true")) e = e := fun _ => rfl
    rw [hand]
    rcases result_encode_xml funTable k with henc | henc
    · change (do
          let lynxGenerated0 ← Elixir.Pealist.«encode_xml/1» (Lynx.Dispatcher.ofTable funTable (k + 8)) resultPayload
          _) = _
      rw [henc]
      have hbin1 : Erlang.erlang.«is_binary/1» (bytesTerm xml1Bytes.toArray) = .ok (.atom "true") := rfl
      have hlen1 : xml1Bytes.length = 278 := by
        simp only [xml1Bytes, List.length_append, xmlHeaderBytes_len, xmlEntryMsgBytes_len,
          xmlEntryNumBytes_len, xmlFooterBytes_len]
      have hsz1 : Erlang.erlang.«byte_size/1» (bytesTerm xml1Bytes.toArray) = .ok (.integer 278) := by
        simp [Erlang.erlang.«byte_size/1», bytesTerm, ByteArray.size, hlen1]
      have hle1 : Erlang.erlang.«=</2» (.integer 278) (.integer 16777200) = .ok (.atom "true") := rfl
      have heq1 : Erlang.erlang.«=:=/2» (.tuple #[.atom "ok", resultPayload])
          (.tuple #[.atom "ok", resultPayload]) = .ok (.atom "true") := rfl
      have hdec1 := result_decode_xml_1
      simp only [xml1Bytes] at hbin1 hsz1 hdec1
      simp only [bind, Except.bind, hbin1, hsz1, hle1, hand, hdec1, heq1]
      rfl
    · change (do
          let lynxGenerated0 ← Elixir.Pealist.«encode_xml/1» (Lynx.Dispatcher.ofTable funTable (k + 8)) resultPayload
          _) = _
      rw [henc]
      have hbin2 : Erlang.erlang.«is_binary/1» (bytesTerm xml2Bytes.toArray) = .ok (.atom "true") := rfl
      have hlen2 : xml2Bytes.length = 278 := by
        simp only [xml2Bytes, List.length_append, xmlHeaderBytes_len, xmlEntryMsgBytes_len,
          xmlEntryNumBytes_len, xmlFooterBytes_len]
      have hsz2 : Erlang.erlang.«byte_size/1» (bytesTerm xml2Bytes.toArray) = .ok (.integer 278) := by
        simp [Erlang.erlang.«byte_size/1», bytesTerm, ByteArray.size, hlen2]
      have hle2 : Erlang.erlang.«=</2» (.integer 278) (.integer 16777200) = .ok (.atom "true") := rfl
      have heq2 : Erlang.erlang.«=:=/2» (.tuple #[.atom "ok", resultPayloadRev])
          (.tuple #[.atom "ok", resultPayload]) = .ok (.atom "true") := rfl
      have hdec2 := result_decode_xml_2
      simp only [xml2Bytes] at hbin2 hsz2 hdec2
      simp only [bind, Except.bind, hbin2, hsz2, hle2, hand, hdec2, heq2]
      rfl
  exact mux_frame_plist_roundtrip tag resultPayload hreq

end MuxPlistProofs
