module

public import Lynx
public import Elixir.Cordial.Error
public import Elixir.Cordial.Wire.AFCFrame
public import Elixir.Cordial.Machine.AFC
public import Elixir.Cordial.MachineLawsTest

@[expose] public section

namespace AFCProofs

set_option linter.unusedSimpArgs false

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
      .ok (.bitstring ⟨(u64Bytes n).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
  simp only [Lynx.Term.Bitstring.integerSegment]
  change Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (n : Int) 64 Bool.true)) = _
  rw [integerBits_little_64_eq_toBits, Lynx.Term.Bitstring.ofBits_toBits_aligned]

private theorem integerSegment_zero_u8 :
    Lynx.Term.Bitstring.integerSegment (.integer 0) (.integer 8) 1 Bool.false =
      .ok (.bitstring ⟨#[0]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := rfl

private theorem matchEnd_empty :
    Lynx.Term.Bitstring.matchEnd (.bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = Bool.true := by
  decide

macro "afc_step" : tactic =>
  `(tactic|
    ((first
        | rw [Elixir.Cordial.Machine.AFC.«step/2»]
        | rw [Elixir.Cordial.Machine.AFC.«dispatch/3»]
        | unfold Elixir.Cordial.Machine.AFC.«handle_response/3»);
     simp [Elixir.Cordial.Machine.AFC.«fail_and_close/2»,
       Elixir.Cordial.Machine.AFC.«closed/1»,
       Elixir.Cordial.Error.«new/1», Elixir.Cordial.Error.«new/2»,
       Elixir.Cordial.Wire.AFCFrame.«op_status/0»,
       Elixir.Cordial.Wire.AFCFrame.«op_data/0»,
       Erlang.maps.«update/3», Erlang.erlang.«/=/2», Erlang.erlang.«==/2»,
       Lynx.Term.getMapKeys, Lynx.Term.mapPut,
       integerSegment_zero_u8, bind, Except.bind,
       Lynx.Term.Bitstring.binarySegment_aligned, Lynx.Term.Bitstring.append_bytes]))

theorem afc_packet_num_mismatch_closes (expected_num got_num path : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«afc_packet_num_mismatch_closes:requires/3»
        expected_num got_num path = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«afc_packet_num_mismatch_closes:ensures/3»
        expected_num got_num path = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.MachineLawsTest.«afc_packet_num_mismatch_closes:requires/3»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨he, he0⟩, hemax⟩, hg⟩, hg0⟩, hgmax⟩, hne⟩, hbin⟩
  cases expected_num <;> simp [Erlang.erlang.«is_integer/1»] at he
  rename_i en
  cases got_num <;> simp [Erlang.erlang.«is_integer/1»] at hg
  rename_i gn
  cases path <;> simp [Erlang.erlang.«is_binary/1»] at hbin
  rename_i pbytes ptrail pvalid
  have hptr0 : ptrail = 0 := by
    rcases ptrail with ⟨tr, htr⟩
    cases tr with
    | zero => rfl
    | succ _ => simp at hbin
  subst hptr0
  rcases pbytes with ⟨⟨pbs⟩⟩
  simp at he0 hemax hg0 hgmax hne
  have hne' : gn ≠ en := fun h => hne h.symm
  simp [Elixir.Cordial.MachineLawsTest.«afc_packet_num_mismatch_closes:ensures/3»,
    Elixir.Cordial.Machine.AFC.«new/0», Elixir.Cordial.Wire.AFCFrame.«op_data/0»]
  repeat (afc_step; try simp [he0, hemax, hg0, hgmax, hne, hne'])

theorem afc_status_error_leaves_channel_open (packet_num code path : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«afc_status_error_leaves_channel_open:requires/3»
        packet_num code path = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«afc_status_error_leaves_channel_open:ensures/3»
        packet_num code path = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.MachineLawsTest.«afc_status_error_leaves_channel_open:requires/3»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨hp, hp0⟩, hpmax⟩, hc⟩, hcpos⟩, hcmax⟩, hbin⟩
  cases packet_num <;> simp [Erlang.erlang.«is_integer/1»] at hp
  rename_i pn
  cases code <;> simp [Erlang.erlang.«is_integer/1»] at hc
  rename_i cn
  cases path <;> simp [Erlang.erlang.«is_binary/1»] at hbin
  rename_i pbytes ptrail pvalid
  have hptr0 : ptrail = 0 := by
    rcases ptrail with ⟨tr, htr⟩
    cases tr with
    | zero => rfl
    | succ _ => simp at hbin
  subst hptr0
  rcases pbytes with ⟨⟨pbs⟩⟩
  simp at hp0 hpmax hcpos hcmax
  obtain ⟨cnn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ cn)
  have hc_lt : cnn < 2 ^ 64 := by omega
  have hc_ne0 : (cnn : Int) ≠ 0 := by omega
  have hmi :
      Lynx.Term.Bitstring.matchInteger
        (.bitstring ⟨(u64Bytes cnn).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
        (.integer 64) 1 Bool.false Bool.true =
      some (.integer cnn, .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
    have h := Lynx.Term.Bitstring.matchInteger_little_bytes (u64Bytes cnn) []
      (Lynx.Term.Bitstring.valid_aligned _) 64 (by simp [u64Bytes])
    rw [u64Bytes_foldr cnn hc_lt, List.append_nil] at h
    exact h
  have hstatus_ok : ∃ r, Elixir.Cordial.Wire.AFCFrame.«status_reason/1» (.integer cnn) = .ok r := by
    unfold Elixir.Cordial.Wire.AFCFrame.«status_reason/1»
    by_cases h0 : (cnn : Int) = 0
    · exact absurd h0 hc_ne0
    · split
      all_goals
        try simp [Erlang.erlang.«is_integer/1», Lynx.Except.guard, Lynx.Except.tryWith, Lynx.Term.true]
        try (rename_i hbad; exact absurd rfl (hbad (cnn : Int)))
  rcases hstatus_ok with ⟨reason, hreason⟩
  have hc_nat_not0 : cnn ≠ 0 := by omega
  simp [Elixir.Cordial.MachineLawsTest.«afc_status_error_leaves_channel_open:ensures/3»,
    Elixir.Cordial.Machine.AFC.«new/0», Elixir.Cordial.Wire.AFCFrame.«op_status/0»,
    integerSegment_u64_little]
  repeat (afc_step; try simp [hp0, hpmax, hmi, matchEnd_empty, Lynx.Term.Bitstring.extract,
    hc_nat_not0, hreason, Lynx.Term.Bitstring.bitSize])

theorem afc_timeout_in_flight_closes (packet_num path : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«afc_timeout_in_flight_closes:requires/2»
        packet_num path = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«afc_timeout_in_flight_closes:ensures/2»
        packet_num path = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.MachineLawsTest.«afc_timeout_in_flight_closes:requires/2»] at requires
  rcases requires with ⟨⟨⟨hp, hp0⟩, hpmax⟩, hbin⟩
  cases packet_num <;> simp [Erlang.erlang.«is_integer/1»] at hp
  rename_i pn
  cases path <;> simp [Erlang.erlang.«is_binary/1»] at hbin
  rename_i pbytes ptrail pvalid
  have hptr0 : ptrail = 0 := by
    rcases ptrail with ⟨tr, htr⟩
    cases tr with
    | zero => rfl
    | succ _ => simp at hbin
  subst hptr0
  rcases pbytes with ⟨⟨pbs⟩⟩
  simp at hp0 hpmax
  simp [Elixir.Cordial.MachineLawsTest.«afc_timeout_in_flight_closes:ensures/2»,
    Elixir.Cordial.Machine.AFC.«new/0»]
  repeat (afc_step; try simp [hp0, hpmax])

theorem afc_closed_rejects_requests_without_sending (packet_num path : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«afc_closed_rejects_requests_without_sending:requires/2»
        packet_num path = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«afc_closed_rejects_requests_without_sending:ensures/2»
        packet_num path = .ok Lynx.Term.true := by
  simp [Elixir.Cordial.MachineLawsTest.«afc_closed_rejects_requests_without_sending:requires/2»] at requires
  rcases requires with ⟨⟨⟨hp, hp0⟩, hpmax⟩, hbin⟩
  cases packet_num <;> simp [Erlang.erlang.«is_integer/1»] at hp
  rename_i pn
  cases path <;> simp [Erlang.erlang.«is_binary/1»] at hbin
  rename_i pbytes ptrail pvalid
  have hptr0 : ptrail = 0 := by
    rcases ptrail with ⟨tr, htr⟩
    cases tr with
    | zero => rfl
    | succ _ => simp at hbin
  subst hptr0
  simp [Elixir.Cordial.MachineLawsTest.«afc_closed_rejects_requests_without_sending:ensures/2»]
  repeat afc_step

end AFCProofs
