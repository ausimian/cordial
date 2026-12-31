module

public import Lynx
public import Elixir.Cordial.Error
public import Elixir.Cordial.Machine.Backoff
public import Elixir.Cordial.MachineLawsTest

@[expose] public section

namespace BackoffProofs

set_option linter.unusedSimpArgs false

private theorem int_compare_isGE (a b : Int) :
    (compare a b).isGE = decide (b ≤ a) := by
  simp only [compare, compareOfLessAndEq]
  split
  · have : ¬(b ≤ a) := by omega
    simp [Ordering.isGE, this]
  · split
    · have : b ≤ a := by omega
      simp [Ordering.isGE, this]
    · have : b ≤ a := by omega
      simp [Ordering.isGE, this]

private theorem int_compare_isGT (a b : Int) :
    (compare a b).isGT = decide (b < a) := by
  simp only [compare, compareOfLessAndEq]
  split
  · have : ¬(b < a) := by omega
    simp [Ordering.isGT, this]
  · split
    · have : ¬(b < a) := by omega
      simp [Ordering.isGT, this]
    · have : b < a := by omega
      simp [Ordering.isGT, this]

private theorem int_compare_isLE (a b : Int) :
    (compare a b).isLE = decide (a ≤ b) := by
  simp only [compare, compareOfLessAndEq]
  split
  · have : a ≤ b := by omega
    simp [Ordering.isLE, this]
  · split
    · have : a ≤ b := by omega
      simp [Ordering.isLE, this]
    · have : ¬(a ≤ b) := by omega
      simp [Ordering.isLE, this]

private theorem capped_base_bounds :
    ∀ (r : Nat) (cur maxD : Int),
      0 < cur → cur ≤ maxD →
      ∃ b : Int,
        Elixir.Cordial.Machine.Backoff.«capped_base/3» (.integer cur) (.integer maxD) (.integer r) =
          .ok (.integer b) ∧ cur ≤ b ∧ b ≤ maxD := by
  intro r
  induction r with
  | zero =>
    intro cur maxD hcur hle
    unfold Elixir.Cordial.Machine.Backoff.«capped_base/3»
    by_cases hge : maxD ≤ cur
    · refine ⟨maxD, ?_, by omega, by omega⟩
      simp [Erlang.erlang.«>=/2», int_compare_isGE, hge]
    · refine ⟨cur, ?_, by omega, hle⟩
      simp [Erlang.erlang.«>=/2», int_compare_isGE, hge]
  | succ r' ih =>
    intro cur maxD hcur hle
    unfold Elixir.Cordial.Machine.Backoff.«capped_base/3»
    by_cases hge : maxD ≤ cur
    · refine ⟨maxD, ?_, by omega, by omega⟩
      simp [Erlang.erlang.«>=/2», int_compare_isGE, hge]
    · have hne : ((r' : Int) + 1) ≠ 0 := by omega
      have hcast : (↑(r' + 1) : Int) = (r' : Int) + 1 := by omega
      by_cases hnext : maxD ≤ cur * 2
      · refine ⟨maxD, ?_, by omega, by omega⟩
        rw [hcast]
        simp [Erlang.erlang.«>=/2», int_compare_isGE, hge, hne, hnext]
      · obtain ⟨b, hb, hblo, hble⟩ := ih (cur * 2) maxD (by omega) (by omega)
        refine ⟨b, ?_, by omega, hble⟩
        rw [hcast]
        have hsub : ((r' : Int) + 1) - 1 = (r' : Int) := by omega
        simp [Erlang.erlang.«>=/2», int_compare_isGE, hge, hne, hnext, hsub, hb]

private theorem jitter_delay_bounds (b j s maxD : Int)
    (hb : 0 < b) (hble : b ≤ maxD)
    (hj0 : 0 ≤ j) (hj1 : j ≤ 1000)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1000) :
    let spread := Int.tdiv (b * j) 1000
    let delay := b - spread + Int.tdiv (spread * s) 1000
    0 ≤ delay ∧ delay ≤ maxD := by
  dsimp only
  have hbj_nonneg : 0 ≤ b * j := Int.mul_nonneg (by omega) hj0
  have hbj_le : b * j ≤ b * 1000 := Int.mul_le_mul_of_nonneg_left hj1 (by omega)
  have hsp_eq : Int.tdiv (b * j) 1000 = (b * j) / 1000 :=
    Int.tdiv_eq_ediv_of_nonneg hbj_nonneg
  have hsp_nonneg : 0 ≤ Int.tdiv (b * j) 1000 := by omega
  have hsp_le : Int.tdiv (b * j) 1000 ≤ b := by omega
  have hss_nonneg : 0 ≤ Int.tdiv (b * j) 1000 * s := Int.mul_nonneg hsp_nonneg hs0
  have hss_le : Int.tdiv (b * j) 1000 * s ≤ Int.tdiv (b * j) 1000 * 1000 :=
    Int.mul_le_mul_of_nonneg_left hs1 hsp_nonneg
  have hadj_eq : Int.tdiv (Int.tdiv (b * j) 1000 * s) 1000 = (Int.tdiv (b * j) 1000 * s) / 1000 :=
    Int.tdiv_eq_ediv_of_nonneg hss_nonneg
  omega

private theorem andAlso_ok_true {a b : Except Lynx.Exception Lynx.Term}
    (h : Lynx.Except.andAlso a b = .ok Lynx.Term.true) :
    a = .ok Lynx.Term.true ∧ b = .ok Lynx.Term.true := by
  unfold Lynx.Except.andAlso at h
  cases ha : a with
  | error e => simp [ha] at h
  | ok v =>
    rw [ha] at h
    cases v with
    | atom s =>
      by_cases hs : s = "true"
      · subst hs
        exact ⟨rfl, h⟩
      · by_cases hf : s = "false"
        · subst hf
          simp [Lynx.Term.true] at h
        · simp [hs, hf] at h
    | _ => simp at h

private theorem ok_int_gt {x y : Int}
    (h : Erlang.erlang.«>/2» (.integer x) (.integer y) = .ok Lynx.Term.true) : y < x := by
  simp [Erlang.erlang.«>/2», int_compare_isGT, Lynx.Term.true] at h
  exact h

private theorem ok_int_ge {x y : Int}
    (h : Erlang.erlang.«>=/2» (.integer x) (.integer y) = .ok Lynx.Term.true) : y ≤ x := by
  simp [Erlang.erlang.«>=/2», int_compare_isGE, Lynx.Term.true] at h
  exact h

private theorem ok_int_le {x y : Int}
    (h : Erlang.erlang.«=</2» (.integer x) (.integer y) = .ok Lynx.Term.true) : x ≤ y := by
  simp [Erlang.erlang.«=</2», int_compare_isLE, Lynx.Term.true] at h
  exact h

private theorem ok_is_int {t : Lynx.Term}
    (h : Erlang.erlang.«is_integer/1» t = .ok Lynx.Term.true) : ∃ n : Int, t = .integer n := by
  cases t with
  | integer n => exact ⟨n, rfl⟩
  | _ => simp [Erlang.erlang.«is_integer/1», Lynx.Term.true] at h

theorem delay_within_bounds (initial_delay max_delay jitter_permille attempt sample_permille : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«delay_within_bounds:requires/5»
        initial_delay max_delay jitter_permille attempt sample_permille = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«delay_within_bounds:ensures/5»
      initial_delay max_delay jitter_permille attempt sample_permille = .ok Lynx.Term.true := by
  unfold Elixir.Cordial.MachineLawsTest.«delay_within_bounds:requires/5» at requires
  have ⟨r1, hs1_raw⟩ := andAlso_ok_true requires
  have ⟨r2, hs0_raw⟩ := andAlso_ok_true r1
  have ⟨r3, hsi_raw⟩ := andAlso_ok_true r2
  have ⟨r4, hatt_raw⟩ := andAlso_ok_true r3
  have ⟨r5, hati_raw⟩ := andAlso_ok_true r4
  have ⟨r6, hj1_raw⟩ := andAlso_ok_true r5
  have ⟨r7, hj0_raw⟩ := andAlso_ok_true r6
  have ⟨r8, hji_raw⟩ := andAlso_ok_true r7
  have ⟨r9, hmax_raw⟩ := andAlso_ok_true r8
  have ⟨r10, hmi_raw⟩ := andAlso_ok_true r9
  have ⟨hii_raw, hinit_raw⟩ := andAlso_ok_true r10
  obtain ⟨initI, rfl⟩ := ok_is_int hii_raw
  obtain ⟨maxI, rfl⟩ := ok_is_int hmi_raw
  obtain ⟨jitI, rfl⟩ := ok_is_int hji_raw
  obtain ⟨attI, rfl⟩ := ok_is_int hati_raw
  obtain ⟨sampI, rfl⟩ := ok_is_int hsi_raw
  have hinit : 0 < initI := ok_int_gt hinit_raw
  have hmax : initI ≤ maxI := ok_int_ge hmax_raw
  have hj0 : 0 ≤ jitI := ok_int_ge hj0_raw
  have hj1 : jitI ≤ 1000 := ok_int_le hj1_raw
  have hatt : 0 ≤ attI := ok_int_ge hatt_raw
  have hs0 : 0 ≤ sampI := ok_int_ge hs0_raw
  have hs1 : sampI ≤ 1000 := ok_int_le hs1_raw
  cases attI with
  | negSucc _ => omega
  | ofNat attN =>
    obtain ⟨b, hb, hblo, hble⟩ := capped_base_bounds attN initI maxI hinit hmax
    have hbpos : 0 < b := by omega
    have ⟨hd0, hdle⟩ := jitter_delay_bounds b jitI sampI maxI hbpos hble hj0 hj1 hs0 hs1
    simp [Elixir.Cordial.MachineLawsTest.«delay_within_bounds:ensures/5»,
      Elixir.Cordial.Machine.Backoff.«next_delay/2»,
      Elixir.Cordial.Machine.Backoff.«exhausted?/2»,
      Erlang.erlang.«is_integer/1», Erlang.erlang.«is_map/1»,
      Erlang.erlang.«>/2», Erlang.erlang.«>=/2», Erlang.erlang.«=</2»,
      Erlang.erlang.«div/2», Erlang.erlang.«=:=/2»,
      Erlang.maps.«update/3», Lynx.Term.getMapKeys, Lynx.Term.mapPut,
      Lynx.Term.isMember, Lynx.Term.true,
      int_compare_isGE, int_compare_isGT, int_compare_isLE,
      hb, hinit, hmax, hj0, hj1, hs0, hs1, hd0, hdle]

theorem max_attempts_exhausts_and_reset_recovers
    (initial_delay max_delay jitter_permille max_attempts sample_permille : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«max_attempts_exhausts_and_reset_recovers:requires/5»
        initial_delay max_delay jitter_permille max_attempts sample_permille = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«max_attempts_exhausts_and_reset_recovers:ensures/5»
      initial_delay max_delay jitter_permille max_attempts sample_permille = .ok Lynx.Term.true := by
  unfold Elixir.Cordial.MachineLawsTest.«max_attempts_exhausts_and_reset_recovers:requires/5» at requires
  have ⟨r1, hs1_raw⟩ := andAlso_ok_true requires
  have ⟨r2, hs0_raw⟩ := andAlso_ok_true r1
  have ⟨r3, hsi_raw⟩ := andAlso_ok_true r2
  have ⟨r4, hma_raw⟩ := andAlso_ok_true r3
  have ⟨r5, hmai_raw⟩ := andAlso_ok_true r4
  have ⟨r6, hj1_raw⟩ := andAlso_ok_true r5
  have ⟨r7, hj0_raw⟩ := andAlso_ok_true r6
  have ⟨r8, hji_raw⟩ := andAlso_ok_true r7
  have ⟨r9, hmax_raw⟩ := andAlso_ok_true r8
  have ⟨r10, hmi_raw⟩ := andAlso_ok_true r9
  have ⟨hii_raw, hinit_raw⟩ := andAlso_ok_true r10
  obtain ⟨initI, rfl⟩ := ok_is_int hii_raw
  obtain ⟨maxI, rfl⟩ := ok_is_int hmi_raw
  obtain ⟨jitI, rfl⟩ := ok_is_int hji_raw
  obtain ⟨maxA, rfl⟩ := ok_is_int hmai_raw
  obtain ⟨sampI, rfl⟩ := ok_is_int hsi_raw
  have hinit : 0 < initI := ok_int_gt hinit_raw
  have hmax : initI ≤ maxI := ok_int_ge hmax_raw
  have hj0 : 0 ≤ jitI := ok_int_ge hj0_raw
  have hj1 : jitI ≤ 1000 := ok_int_le hj1_raw
  have hma : 0 < maxA := ok_int_gt hma_raw
  have hs0 : 0 ≤ sampI := ok_int_ge hs0_raw
  have hs1 : sampI ≤ 1000 := ok_int_le hs1_raw
  obtain ⟨b, hb, hblo, hble⟩ := capped_base_bounds 0 initI maxI hinit hmax
  have hbpos : 0 < b := by omega
  have ⟨hd0, hdle⟩ := jitter_delay_bounds b jitI sampI maxI hbpos hble hj0 hj1 hs0 hs1
  have hma_nonneg : 0 ≤ maxA := by omega
  have hma_not_le0 : ¬(maxA ≤ 0) := by omega
  have h0 : (↑(0 : Nat) : Int) = 0 := rfl
  rw [h0] at hb
  simp [Elixir.Cordial.MachineLawsTest.«max_attempts_exhausts_and_reset_recovers:ensures/5»,
    Elixir.Cordial.Machine.Backoff.«next_delay/2»,
    Elixir.Cordial.Machine.Backoff.«reset/1»,
    Elixir.Cordial.Machine.Backoff.«exhausted?/2»,
    Erlang.erlang.«is_integer/1», Erlang.erlang.«is_map/1»,
    Erlang.erlang.«>/2», Erlang.erlang.«>=/2», Erlang.erlang.«=</2»,
    Erlang.erlang.«div/2», Erlang.erlang.«=:=/2»,
    Erlang.maps.«update/3», Lynx.Term.getMapKeys, Lynx.Term.mapPut,
    Lynx.Term.isMember, Lynx.Term.true,
    int_compare_isGE, int_compare_isGT, int_compare_isLE,
    hb, hinit, hmax, hj0, hj1, hs0, hs1, hma_nonneg, hma_not_le0, hd0, hdle]

theorem zero_jitter_first_steps_double_and_cap
    (initial_delay max_delay sample_permille : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«zero_jitter_first_steps_double_and_cap:requires/3»
        initial_delay max_delay sample_permille = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«zero_jitter_first_steps_double_and_cap:ensures/3»
      initial_delay max_delay sample_permille = .ok Lynx.Term.true := by
  unfold Elixir.Cordial.MachineLawsTest.«zero_jitter_first_steps_double_and_cap:requires/3» at requires
  have ⟨r1, hs1_raw⟩ := andAlso_ok_true requires
  have ⟨r2, hs0_raw⟩ := andAlso_ok_true r1
  have ⟨r3, hsi_raw⟩ := andAlso_ok_true r2
  have ⟨r4, hmax_raw⟩ := andAlso_ok_true r3
  have ⟨r5, hmi_raw⟩ := andAlso_ok_true r4
  have ⟨hii_raw, hinit_raw⟩ := andAlso_ok_true r5
  obtain ⟨initI, rfl⟩ := ok_is_int hii_raw
  obtain ⟨maxI, rfl⟩ := ok_is_int hmi_raw
  obtain ⟨sampI, rfl⟩ := ok_is_int hsi_raw
  have hinit : 0 < initI := ok_int_gt hinit_raw
  have hmax : initI ≤ maxI := ok_int_ge hmax_raw
  have hs0 : 0 ≤ sampI := ok_int_ge hs0_raw
  have hs1 : sampI ≤ 1000 := ok_int_le hs1_raw
  have h1ne0 : (1 : Int) ≠ 0 := by omega
  by_cases hge : maxI ≤ initI
  · have heq : initI = maxI := by omega
    subst heq
    have h2ge : initI ≤ initI * 2 := by omega
    have hcb0 :
        Elixir.Cordial.Machine.Backoff.«capped_base/3»
          (.integer initI) (.integer initI) (.integer 0) = .ok (.integer initI) := by
      unfold Elixir.Cordial.Machine.Backoff.«capped_base/3»
      simp [Erlang.erlang.«>=/2», int_compare_isGE]
    have hcb1 :
        Elixir.Cordial.Machine.Backoff.«capped_base/3»
          (.integer initI) (.integer initI) (.integer 1) = .ok (.integer initI) := by
      unfold Elixir.Cordial.Machine.Backoff.«capped_base/3»
      simp [Erlang.erlang.«>=/2», int_compare_isGE]
    simp [Elixir.Cordial.MachineLawsTest.«zero_jitter_first_steps_double_and_cap:ensures/3»,
      Elixir.Cordial.Machine.Backoff.«next_delay/2»,
      Elixir.Cordial.Machine.Backoff.«exhausted?/2»,
      Erlang.erlang.«is_integer/1», Erlang.erlang.«is_map/1»,
      Erlang.erlang.«>/2», Erlang.erlang.«>=/2», Erlang.erlang.«=</2»,
      Erlang.erlang.«div/2», Erlang.erlang.«=:=/2»,
      Erlang.maps.«update/3», Lynx.Term.getMapKeys, Lynx.Term.mapPut,
      Lynx.Term.isMember, Lynx.Term.true,
      int_compare_isGE, int_compare_isGT, int_compare_isLE,
      hcb0, hcb1, hinit, h2ge, hs0, hs1]
  · have hcb0 :
        Elixir.Cordial.Machine.Backoff.«capped_base/3»
          (.integer initI) (.integer maxI) (.integer 0) = .ok (.integer initI) := by
      unfold Elixir.Cordial.Machine.Backoff.«capped_base/3»
      simp [Erlang.erlang.«>=/2», int_compare_isGE, hge]
    by_cases h2ge : maxI ≤ initI * 2
    · have hcb1 :
          Elixir.Cordial.Machine.Backoff.«capped_base/3»
            (.integer initI) (.integer maxI) (.integer 1) = .ok (.integer maxI) := by
        unfold Elixir.Cordial.Machine.Backoff.«capped_base/3»
        simp [Erlang.erlang.«>=/2», int_compare_isGE, hge, h1ne0, h2ge]
      simp [Elixir.Cordial.MachineLawsTest.«zero_jitter_first_steps_double_and_cap:ensures/3»,
        Elixir.Cordial.Machine.Backoff.«next_delay/2»,
        Elixir.Cordial.Machine.Backoff.«exhausted?/2»,
        Erlang.erlang.«is_integer/1», Erlang.erlang.«is_map/1»,
        Erlang.erlang.«>/2», Erlang.erlang.«>=/2», Erlang.erlang.«=</2»,
        Erlang.erlang.«div/2», Erlang.erlang.«=:=/2»,
        Erlang.maps.«update/3», Lynx.Term.getMapKeys, Lynx.Term.mapPut,
        Lynx.Term.isMember, Lynx.Term.true,
        int_compare_isGE, int_compare_isGT, int_compare_isLE,
        hcb0, hcb1, hinit, hmax, hge, h2ge, hs0, hs1]
    · have hcb1 :
          Elixir.Cordial.Machine.Backoff.«capped_base/3»
            (.integer initI) (.integer maxI) (.integer 1) = .ok (.integer (initI * 2)) := by
        unfold Elixir.Cordial.Machine.Backoff.«capped_base/3»
        simp [Erlang.erlang.«>=/2», int_compare_isGE, hge, h1ne0, h2ge]
        unfold Elixir.Cordial.Machine.Backoff.«capped_base/3»
        simp [Erlang.erlang.«>=/2», int_compare_isGE, h2ge]
      simp [Elixir.Cordial.MachineLawsTest.«zero_jitter_first_steps_double_and_cap:ensures/3»,
        Elixir.Cordial.Machine.Backoff.«next_delay/2»,
        Elixir.Cordial.Machine.Backoff.«exhausted?/2»,
        Erlang.erlang.«is_integer/1», Erlang.erlang.«is_map/1»,
        Erlang.erlang.«>/2», Erlang.erlang.«>=/2», Erlang.erlang.«=</2»,
        Erlang.erlang.«div/2», Erlang.erlang.«=:=/2»,
        Erlang.maps.«update/3», Lynx.Term.getMapKeys, Lynx.Term.mapPut,
        Lynx.Term.isMember, Lynx.Term.true,
        int_compare_isGE, int_compare_isGT, int_compare_isLE,
        hcb0, hcb1, hinit, hmax, hge, h2ge, hs0, hs1]

theorem retryable_classification (detail : Lynx.Term) :
    Elixir.Cordial.MachineLawsTest.«retryable_classification:ensures/1» detail =
      .ok Lynx.Term.true := by
  rfl

theorem downward_jitter_respects_spread
    (initial_delay max_delay jitter_permille attempt sample_permille : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«downward_jitter_respects_spread:requires/5»
        initial_delay max_delay jitter_permille attempt sample_permille = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«downward_jitter_respects_spread:ensures/5»
      initial_delay max_delay jitter_permille attempt sample_permille = .ok Lynx.Term.true := by
  unfold Elixir.Cordial.MachineLawsTest.«downward_jitter_respects_spread:requires/5» at requires
  have ⟨r1, hs1_raw⟩ := andAlso_ok_true requires
  have ⟨r2, hs0_raw⟩ := andAlso_ok_true r1
  have ⟨r3, hsi_raw⟩ := andAlso_ok_true r2
  have ⟨r4, hatt_raw⟩ := andAlso_ok_true r3
  have ⟨r5, hati_raw⟩ := andAlso_ok_true r4
  have ⟨r6, hj1_raw⟩ := andAlso_ok_true r5
  have ⟨r7, hj0_raw⟩ := andAlso_ok_true r6
  have ⟨r8, hji_raw⟩ := andAlso_ok_true r7
  have ⟨r9, hmax_raw⟩ := andAlso_ok_true r8
  have ⟨r10, hmi_raw⟩ := andAlso_ok_true r9
  have ⟨hii_raw, hinit_raw⟩ := andAlso_ok_true r10
  obtain ⟨initI, rfl⟩ := ok_is_int hii_raw
  obtain ⟨maxI, rfl⟩ := ok_is_int hmi_raw
  obtain ⟨jitI, rfl⟩ := ok_is_int hji_raw
  obtain ⟨attI, rfl⟩ := ok_is_int hati_raw
  obtain ⟨sampI, rfl⟩ := ok_is_int hsi_raw
  have hinit : 0 < initI := ok_int_gt hinit_raw
  have hmax : initI ≤ maxI := ok_int_ge hmax_raw
  have hj0 : 0 ≤ jitI := ok_int_ge hj0_raw
  have hj1 : jitI ≤ 1000 := ok_int_le hj1_raw
  have hatt : 0 ≤ attI := ok_int_ge hatt_raw
  have hs0 : 0 ≤ sampI := ok_int_ge hs0_raw
  have hs1 : sampI ≤ 1000 := ok_int_le hs1_raw
  cases attI with
  | negSucc _ => omega
  | ofNat attN =>
    obtain ⟨b, hb, hblo, hble⟩ := capped_base_bounds attN initI maxI hinit hmax
    have hbpos : 0 < b := by omega
    have ⟨_, hdle⟩ := jitter_delay_bounds b jitI sampI maxI hbpos hble hj0 hj1 hs0 hs1
    have hbj_nonneg : 0 ≤ b * jitI := Int.mul_nonneg (by omega) hj0
    have hij_nonneg : 0 ≤ initI * jitI := Int.mul_nonneg (by omega) hj0
    have hsp_b_eq : Int.tdiv (b * jitI) 1000 = (b * jitI) / 1000 :=
      Int.tdiv_eq_ediv_of_nonneg hbj_nonneg
    have hsp_i_eq : Int.tdiv (initI * jitI) 1000 = (initI * jitI) / 1000 :=
      Int.tdiv_eq_ediv_of_nonneg hij_nonneg
    have hsp_b_nonneg : 0 ≤ Int.tdiv (b * jitI) 1000 := by omega
    have hss_nonneg : 0 ≤ Int.tdiv (b * jitI) 1000 * sampI := Int.mul_nonneg hsp_b_nonneg hs0
    have hadj_nonneg : 0 ≤ Int.tdiv (Int.tdiv (b * jitI) 1000 * sampI) 1000 := by
      rw [Int.tdiv_eq_ediv_of_nonneg hss_nonneg]
      omega
    have hmono_mul : (b - initI) * jitI ≤ (b - initI) * 1000 :=
      Int.mul_le_mul_of_nonneg_left hj1 (by omega)
    have hdiff_le : b * jitI - initI * jitI ≤ (b - initI) * 1000 := by
      have : (b - initI) * jitI = b * jitI - initI * jitI := Int.sub_mul b initI jitI
      omega
    have hlo : initI - Int.tdiv (initI * jitI) 1000 ≤
        b - Int.tdiv (b * jitI) 1000 + Int.tdiv (Int.tdiv (b * jitI) 1000 * sampI) 1000 := by
      omega
    simp [Elixir.Cordial.MachineLawsTest.«downward_jitter_respects_spread:ensures/5»,
      Elixir.Cordial.Machine.Backoff.«next_delay/2»,
      Elixir.Cordial.Machine.Backoff.«exhausted?/2»,
      Erlang.erlang.«is_integer/1», Erlang.erlang.«is_map/1»,
      Erlang.erlang.«>/2», Erlang.erlang.«>=/2», Erlang.erlang.«=</2»,
      Erlang.erlang.«div/2»,
      Erlang.maps.«update/3», Lynx.Term.getMapKeys, Lynx.Term.mapPut,
      Lynx.Term.isMember, Lynx.Term.true,
      int_compare_isGE, int_compare_isGT, int_compare_isLE,
      hb, hinit, hmax, hj0, hj1, hs0, hs1, hlo, hdle]

theorem unknown_reason_is_non_retryable (reason detail : Lynx.Term)
    (requires :
      Elixir.Cordial.MachineLawsTest.«unknown_reason_is_non_retryable:requires/2»
        reason detail = .ok Lynx.Term.true) :
    Elixir.Cordial.MachineLawsTest.«unknown_reason_is_non_retryable:ensures/2»
      reason detail = .ok Lynx.Term.true := by
  unfold Elixir.Cordial.MachineLawsTest.«unknown_reason_is_non_retryable:requires/2» at requires
  have ⟨r1, hnt_raw⟩ := andAlso_ok_true requires
  have ⟨r2, hnte_raw⟩ := andAlso_ok_true r1
  have ⟨hatom_raw, hnc_raw⟩ := andAlso_ok_true r2
  cases reason with
  | atom s =>
    have hnc : s ≠ "closed" := by
      intro h; subst h
      simp [Erlang.erlang.«=/=/2», Lynx.Term.true] at hnc_raw
    have hnte : s ≠ "transport_error" := by
      intro h; subst h
      simp [Erlang.erlang.«=/=/2», Lynx.Term.true] at hnte_raw
    have hnt : s ≠ "timeout" := by
      intro h; subst h
      simp [Erlang.erlang.«=/=/2», Lynx.Term.true] at hnt_raw
    simp [Elixir.Cordial.MachineLawsTest.«unknown_reason_is_non_retryable:ensures/2»,
      Elixir.Cordial.Error.«new/2»,
      Elixir.Cordial.Machine.Backoff.«retryable?/1»,
      Erlang.erlang.«is_atom/1», Erlang.erlang.«=:=/2»,
      Lynx.Term.getMapKeys, Lynx.Term.true, hnc, hnte, hnt]
  | _ =>
    simp [Erlang.erlang.«is_atom/1», Lynx.Term.true] at hatom_raw

end BackoffProofs
