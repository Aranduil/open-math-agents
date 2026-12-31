import OMAReductions.R_Erdos312_erdos_312_R3_H2_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
# Non-squarefree intermediate denominators

Counting prime divisors with harmonic weights bounds the mass by 2592 times
one plus the harmonic number, contradicting the required lower bound.
-/

open Finset Real

section

private noncomputable def hLevel (n : ℕ) : ℝ := 1 + (harmonic n : ℝ)

private lemma harmonic_sum_real (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ Icc 1 n, (k : ℝ)⁻¹ := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

private lemma hLevel_ge (n : ℕ) : 1 ≤ hLevel n := by
  rw [hLevel, harmonic_sum_real]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

private lemma hLevel_pos (n : ℕ) : 0 < hLevel n := zero_lt_one.trans_le (hLevel_ge n)

private lemma log_le_harm (n : ℕ) (hn : 0 < n) : log n ≤ (harmonic n : ℝ) := by
  refine le_trans ?_ (log_add_one_le_harmonic n)
  exact log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)

-- The harmonic increments telescope after division by the current level.
private lemma telescope (N : ℕ) :
    ∑ j ∈ Icc 1 N, (j : ℝ)⁻¹ / hLevel j ≤ log (hLevel N) := by
  induction N with
  | zero => simp [hLevel]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    have ha := hLevel_pos n
    have hb := hLevel_pos (n + 1)
    have h := log_le_sub_one_of_pos (div_pos ha hb)
    rw [log_div ha.ne' hb.ne'] at h
    have step : hLevel (n + 1) = hLevel n + (↑(n + 1 : ℕ) : ℝ)⁻¹ := by
      simp only [hLevel, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, add_assoc]
    have heq : (↑(n + 1 : ℕ) : ℝ)⁻¹ / hLevel (n + 1) = 1 - hLevel n / hLevel (n + 1) := by
      rw [one_sub_div hb.ne']
      congr 1
      linarith only [step]
    linarith only [h, ih, heq]

private def primesSq (N : ℕ) := (Icc 1 N).filter fun p => Nat.Prime p ∧ p * p ≤ N

private noncomputable def wt (j : ℕ) : ℝ := (j : ℝ)⁻¹ / hLevel j ^ 2

private lemma wt_nn (j : ℕ) : 0 ≤ wt j := by unfold wt; positivity

private lemma row_bound (N j : ℕ) (hj : 0 < j) :
    (∑ p ∈ primesSq N, if p ∣ j then log p * wt j else 0) ≤ (j : ℝ)⁻¹ / hLevel j := by
  rw [← sum_filter, ← sum_mul]
  have sub : (primesSq N).filter (· ∣ j) ⊆ j.primeFactors := by
    intro p hp
    obtain ⟨hpN, hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hpN).2.1, hd, hj.ne'⟩
  have hsum : ∑ p ∈ (primesSq N).filter (· ∣ j), log p ≤ hLevel j := by
    have pos : ∀ p ∈ j.primeFactors, (0 : ℝ) < p :=
      fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    calc
      _ ≤ ∑ p ∈ j.primeFactors, log p :=
        sum_le_sum_of_subset_of_nonneg sub fun p hp _ =>
          log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
      _ = log (∏ p ∈ j.primeFactors, (p : ℝ)) :=
        (log_prod fun p hp => (pos p hp).ne').symm
      _ ≤ log j := log_le_log (prod_pos pos)
        (by
          rw [← Nat.cast_prod]
          exact Nat.cast_le.mpr (Nat.le_of_dvd hj (Nat.prod_primeFactors_dvd j)))
      _ ≤ hLevel j := (log_le_harm j hj).trans (le_add_of_nonneg_left zero_le_one)
  refine (mul_le_mul_of_nonneg_right hsum (wt_nn j)).trans_eq ?_
  have := hLevel_pos j
  unfold wt
  field_simp

private lemma column_bound (N p : ℕ) (hp : p ∈ primesSq N) :
    (p : ℝ)⁻¹ ≤ 36 * ∑ j ∈ Icc 1 N, if p ∣ j then log p * wt j else 0 := by
  obtain ⟨_, hpr, hsq⟩ := mem_filter.mp hp
  have hp0 := hpr.pos
  have hl : 1 / 2 ≤ log p :=
    le_trans (by linarith [log_two_gt_d9]) (log_le_log (by norm_num : (0 : ℝ) < 2)
      (by exact_mod_cast hpr.two_le))
  have hl0 : 0 < log p := by linarith
  have sub : (Icc 1 p).image (p * ·) ⊆ (Icc 1 N).filter (p ∣ ·) := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    obtain ⟨h1, h2⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp0 h1,
      (Nat.mul_le_mul_left p h2).trans hsq⟩, dvd_mul_right _ _⟩
  rw [← sum_filter]
  calc
    _ = (p : ℝ)⁻¹ / log p * log p := (div_mul_cancel₀ _ hl0.ne').symm
    _ ≤ (p : ℝ)⁻¹ / log p * (harmonic p : ℝ) :=
      mul_le_mul_of_nonneg_left (log_le_harm p hp0) (by positivity)
    _ ≤ 36 * ∑ j ∈ (Icc 1 p).image (p * ·), log p * wt j := by
      rw [harmonic_sum_real, mul_sum, sum_image, mul_sum]
      · refine sum_le_sum fun k hk => ?_
        obtain ⟨hk1, hkp⟩ := mem_Icc.mp hk
        have hk0 : 0 < k := hk1
        have hlev : hLevel (p * k) ≤ 6 * log p := by
          have hlog := log_le_log (show (0 : ℝ) < ↑(p * k) by positivity)
            (Nat.cast_le.mpr (Nat.mul_le_mul_left p hkp))
          rw [Nat.cast_mul p p, log_mul (by positivity) (by positivity)] at hlog
          unfold hLevel
          linarith only [hl, hlog, harmonic_le_one_add_log (p * k)]
        calc
          _ = 36 * (log p * ((↑(p * k) : ℝ)⁻¹ / (6 * log p) ^ 2)) := by
            rw [Nat.cast_mul]
            field_simp; ring
          _ ≤ 36 * (log p * wt (p * k)) := by
            unfold wt
            have := hLevel_pos (p * k)
            gcongr
      · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp0 h
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
      (fun j _ _ => mul_nonneg hl0.le (wt_nn j))) (by norm_num)

private lemma primes_bound (N : ℕ) :
    ∑ p ∈ primesSq N, (p : ℝ)⁻¹ ≤ 36 * log (hLevel N) := by
  refine (sum_le_sum (column_bound N)).trans ?_
  rw [← mul_sum, sum_comm]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum fun j hj =>
    row_bound N j (mem_Icc.mp hj).1).trans (telescope N)) (by norm_num)


-- Choose one square divisor for each distinct denominator. The resulting
-- pair (p,k) determines n, so extending to the whole rectangle only adds mass.
private lemma mass_bound (N K : ℕ) (C : Multiset ℕ)
    (hmem : ∀ n ∈ C, 0 < n ∧ n ≤ N ∧ n ≤ K)
    (hsq : ∀ n ∈ C, ¬ Squarefree n)
    (hcnt : ∀ n ∈ C, ∀ p : ℕ, Nat.Prime p → p ∣ n → C.count n < p) :
    (C.map fun n : ℕ => (n : ℝ)⁻¹).sum ≤
      (∑ p ∈ primesSq N, (p : ℝ)⁻¹) * (harmonic K : ℝ) := by
  let T := primesSq N ×ˢ Icc 1 K
  let cost := fun x : ℕ × ℕ => (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹
  have cover : ∀ n ∈ C.toFinset, ∃ x : ℕ × ℕ, x ∈ T ∧ n = x.1 * x.1 * x.2 ∧
      (C.count n : ℝ) * (n : ℝ)⁻¹ ≤ cost x := by
    intro n hn
    have hnC := Multiset.mem_toFinset.mp hn
    obtain ⟨hn0, hnN, hnK⟩ := hmem n hnC
    have hs := hsq n hnC
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p, hp, hd⟩ := hs
    have hp0 := hp.pos
    have hp2 := (Nat.le_of_dvd hn0 hd).trans hnN
    have hc := hcnt n hnC p hp (dvd_trans (dvd_mul_right p p) hd)
    obtain ⟨k, rfl⟩ := hd
    have hk : 0 < k := by by_contra! h; rw [show k = 0 by omega, mul_zero] at hn0; omega
    refine ⟨(p, k), mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hp0, (Nat.le_mul_of_pos_right p hp0).trans hp2⟩, hp, hp2⟩,
      mem_Icc.mpr ⟨hk, (Nat.le_mul_of_pos_left k (Nat.mul_pos hp0 hp0)).trans hnK⟩⟩, rfl, ?_⟩
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc.le) (by positivity)).trans_eq ?_
    simp only [cost, Nat.cast_mul]
    field_simp
  choose! f hf heq hle using cover
  have hinj : Set.InjOn f C.toFinset := by
    intro a ha b hb h
    rw [heq a ha, heq b hb, h]
  rw [sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  calc
    _ ≤ ∑ n ∈ C.toFinset, cost (f n) := sum_le_sum hle
    _ = ∑ x ∈ C.toFinset.image f, cost x := (sum_image hinj).symm
    _ ≤ ∑ x ∈ T, cost x := sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.mpr hf) (fun x _ _ => by unfold cost; positivity)
    _ = (∑ p ∈ primesSq N, (p : ℝ)⁻¹) * (harmonic K : ℝ) := by
      unfold T
      rw [harmonic_sum_real, sum_product, sum_mul]
      simp only [cost, mul_sum]


private lemma cutoff_bound {L : ℝ} (hL : 1 < L) :
    (harmonic ⌊2 * exp (70 * L / log L)⌋₊ : ℝ) ≤ 72 * L / log L := by
  have hpos : 0 < L := zero_lt_one.trans hL
  have hl := log_pos hL
  have hx : 1 ≤ 2 * exp (70 * L / log L) := by
    have := one_le_exp_iff.mpr (show 0 ≤ 70 * L / log L by positivity)
    linarith
  refine (harmonic_floor_le_one_add_log _ hx).trans ?_
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]
  have h2 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have hratio : 1 ≤ L / log L := by
    rw [le_div_iff₀ hl]
    linarith [log_le_sub_one_of_pos hpos]
  rw [mul_div_assoc, mul_div_assoc]
  linarith

end

theorem OMA.solution : OMA.R_Erdos312_erdos_312_R3_H2_R1_H2_R1.H3 := by
  refine ⟨1000, by norm_num, ?_⟩
  intro N C
  dsimp only
  intro hmem _ hrange hsq hcnt _ _ _ hm
  exfalso
  let L := hLevel N
  have hL0 : 0 < L := hLevel_pos N
  change 6 * 1000 * L < (C.map fun n : ℕ => (n : ℝ)⁻¹).sum at hm
  obtain ⟨n, hn⟩ : ∃ n, n ∈ C := by
    by_contra! h
    rw [Multiset.eq_zero_of_forall_notMem h] at hm
    simp only [Multiset.map_zero, Multiset.sum_zero] at hm
    linarith
  have hN : N ≠ 0 := by have := hmem n hn; omega
  have hL : 1 < L := by
    have hh : (0 : ℝ) < harmonic N := by exact_mod_cast harmonic_pos hN
    exact lt_add_of_pos_right 1 hh
  let K := ⌊2 * exp (70 * L / log L)⌋₊
  have hu := mass_bound N K C (fun a ha =>
    ⟨lt_of_lt_of_le (by decide : 0 < 2) (hmem a ha).1, (hmem a ha).2.2,
      Nat.le_floor (hrange a ha).2.le⟩) hsq
    (fun a ha p hp hd => ((hcnt a ha).2 p hp hd).2)
  have hk : (0 : ℝ) ≤ harmonic K := by
    rw [harmonic_sum_real]
    exact sum_nonneg fun _ _ => by positivity
  have hl := log_pos hL
  have hprod : (∑ p ∈ primesSq N, (p : ℝ)⁻¹) * (harmonic K : ℝ) ≤ 2592 * L := by
    refine (mul_le_mul (primes_bound N) (cutoff_bound hL) hk
      (show 0 ≤ 36 * log L by positivity)).trans_eq ?_
    change 36 * log L * (72 * L / log L) = 2592 * L
    field_simp; ring
  linarith only [hm, hu, hprod, hL0]
