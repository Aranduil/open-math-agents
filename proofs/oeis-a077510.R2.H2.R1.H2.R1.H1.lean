import OMAReductions.R_oeis_a077510_R2_H2_R1_H2_R1

/-!
Cover each range by adjoining intervals of the form [a,q), using a
prime q at most a + a / d. For any k in the interval the same q works.
The two denominators come from upper bounds on the logarithm. The search
below is only a way to find candidates. A step can extend the covered
range only after checking both the gap and a primality certificate.

As in the R2 reduction, primality is checked by a gcd with a primorial.
Here we use the product of the primes up to 900.
-/

open OMA.R_oeis_a077510_R2

private def wheel : ℕ :=
  39169714497218269431095130947561967435960269058312086297124216378468556401875673289422977602743393018989252206069946262429068548750377847406362785661230847712883579282943383335594105218408472162260618301649599660338380871739304422828302182366939708610198584427426892521757483148943645233594796791296895074253280745956118906986594589785240514227036841641736224221103083496110

private def seek : ℕ → ℕ → ℕ
  | 0, q => q
  | n + 1, q => if Nat.gcd q wheel = 1 then q else seek n (q - 1)

private def jump (d a : ℕ) : ℕ :=
  let q := seek 80 (a + a / d)
  if 900 < q ∧ q < 811801 ∧ Nat.gcd q wheel = 1 ∧ (q - a) * d ≤ a then q else a

private def reach (d a : ℕ) : ℕ → ℕ
  | 0 => a
  | n + 1 => jump d (reach d a n)

set_option maxRecDepth 4000 in
private lemma wheel_ok : ∀ d : Fin (900 + 1), 2 ≤ d.1 → 1 < Nat.gcd d.1 wheel := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
private lemma lower_range : 500000 < reach 4315 397039 1115 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma upper_range : 794076 < reach 4900 500001 2475 := by decide +kernel

private lemma cover (d a n k : ℕ) (ha : a ≤ k) (hk : k < reach d a n) :
    ∃ q : ℕ, q.Prime ∧ k < q ∧ (q - k) * d ≤ k := by
  induction n with
  | zero => exact (hk.not_ge ha).elim
  | succ n ih =>
    by_cases h : k < reach d a n
    · exact ih h
    have hle := Nat.le_of_not_lt h
    rw [reach] at hk
    generalize reach d a n = u at hk hle
    simp only [jump] at hk
    split at hk
    · rename_i hq
      obtain ⟨hl, hu, hg, gap⟩ := hq
      refine ⟨_, prime_of_coprime_primorial 900 wheel _ (by decide) wheel_ok hl hu hg, hk, ?_⟩
      exact (Nat.mul_le_mul_right d (Nat.sub_le_sub_left hle _)).trans (gap.trans hle)
    · exact (hk.not_ge hle).elim

private lemma gapBound {k q d : ℕ} (hk : 397038 < k) (h : (q - k) * d ≤ k)
    (hd : 25 * Real.log k ^ 2 ≤ (d : ℝ)) :
    (q : ℝ) ≤ (k : ℝ) * (1 + 1 / (25 * (Real.log (k : ℝ)) ^ 2)) := by
  have hl := Real.log_pos (show (1 : ℝ) < k by exact_mod_cast (show 1 < k by omega))
  rw [mul_add, mul_one, mul_one_div]
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ (by positivity : 0 < 25 * Real.log k ^ 2)).mpr
  rcases le_total k q with hge | hle
  · have hq : ((q : ℝ) - k) * d ≤ k := by
      rw [← Nat.cast_sub hge]
      exact_mod_cast h
    exact (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr (by exact_mod_cast hge))).trans hq
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hle))
      (by positivity)).trans (by positivity)

private lemma realBound {k q : ℕ} (hk : 397038 < k) (ht : k ≤ 794076)
    (h : (q - k) * 4900 ≤ k) :
    (q : ℝ) ≤ (k : ℝ) * (1 + 1 / (25 * (Real.log (k : ℝ)) ^ 2)) := by
  have hk₁ : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hl := Real.log_pos hk₁
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hu : Real.log k < 14 := by
    apply (Real.log_lt_iff_lt_exp (by linarith : (0 : ℝ) < k)).mpr
    calc
      (k : ℝ) ≤ 794076 := by exact_mod_cast ht
      _ < (2.7 : ℝ) ^ 14 := by norm_num
      _ ≤ (Real.exp 1) ^ 14 := by gcongr
      _ = Real.exp 14 := by rw [← Real.exp_nat_mul]; norm_num
  apply gapBound hk h
  norm_num
  nlinarith

private lemma realBoundSmall {k q : ℕ} (hk : 397038 < k) (ht : k ≤ 500000)
    (h : (q - k) * 4315 ≤ k) :
    (q : ℝ) ≤ (k : ℝ) * (1 + 1 / (25 * (Real.log (k : ℝ)) ^ 2)) := by
  have hk₁ : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hl := Real.log_pos hk₁
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hu : Real.log k < 197 / 15 := by
    apply (Real.log_lt_iff_lt_exp (by linarith : (0 : ℝ) < k)).mpr
    calc
      (k : ℝ) ≤ 500000 := by exact_mod_cast ht
      _ < (2.718 : ℝ) ^ 13 * (2 / 15 + 1) := by norm_num
      _ ≤ Real.exp 1 ^ 13 * Real.exp (2 / 15) :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) he.le _) (Real.add_one_le_exp _)
          (by norm_num) (by positivity)
      _ = Real.exp (197 / 15) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  apply gapBound hk h
  norm_num
  nlinarith

theorem OMA.solution : OMA.R_oeis_a077510_R2_H2_R1_H2_R1.H1 := by
  intro k hk ht
  by_cases h : k ≤ 500000
  · obtain ⟨q, hp, hq, gap⟩ := cover 4315 397039 1115 k hk (h.trans_lt lower_range)
    exact ⟨q, hp, hq, realBoundSmall hk h gap⟩
  · obtain ⟨q, hp, hq, gap⟩ := cover 4900 500001 2475 k (by omega) (ht.trans_lt upper_range)
    exact ⟨q, hp, hq, realBound hk ht gap⟩
