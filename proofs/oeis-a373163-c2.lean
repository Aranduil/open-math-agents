import OMAStatements.S_oeis_a373163_c2

open OMA.S_oeis_a373163_c2
open scoped BigOperators

private theorem complement (n : ℕ) (hn : 2 ≤ n) :
    1 - fraction n = ((n : ℝ) + 2) / (2 * ((n : ℝ)^2 + n + 1)) := by
  let x : ℝ := n
  have hx : 2 ≤ x := by
    change (2 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hx0 : x ≠ 0 := by linarith
  let a (k : ℕ) := Real.cos (2 * k * Real.pi / 3) / x ^ k
  have hs : Summable a := by
    apply Summable.of_norm_bounded (g := fun k => (1 / x) ^ k)
    · apply summable_geometric_of_lt_one
      · positivity
      · apply (div_lt_one (by linarith : 0 < x)).2
        linarith
    · intro k
      simp only [a, Real.norm_eq_abs, abs_div, abs_pow, one_div_pow, abs_of_pos (by linarith : 0 < x)]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
  have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hd : Real.cos (2 * 2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * 2 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring,
      Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, hc]
    ring
  have hshift (k : ℕ) : a (k + 3) = a k / x^3 := by
    simp only [a, Nat.cast_add, Nat.cast_ofNat, pow_add]
    rw [show 2 * ((k : ℝ) + 3) * Real.pi / 3 =
      2 * k * Real.pi / 3 + 2 * Real.pi by ring, Real.cos_add_two_pi, div_div]
  have he := hs.sum_add_tsum_nat_add 3
  rw [show (fun k => a (k + 3)) = (fun k => a k / x^3) from funext hshift,
    tsum_div_const] at he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at he
  simp only [a, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_mul,
    zero_div, Real.cos_zero, pow_zero, div_one, mul_one, hc, hd] at he
  change 1 - (∑' k, a k) = _
  change _ = (x + 2) / (2 * (x^2 + x + 1))
  have hp : 2 * (x^2 + x + 1) ≠ 0 := by positivity
  let T := ∑' k, a k
  change 0 + 1 + -(1 / 2) / x ^ 1 + -(1 / 2) / x ^ 2 + T / x ^ 3 = T at he
  field_simp [hx0] at he
  field_simp [hx0, hp]
  change (1 - T) * 2 * (x * (x + 1) + 1) = x + 2
  have hm : (x - 1) * ((1 - T) * 2 * (x * (x + 1) + 1) - (x + 2)) = 0 := by
    linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (by linarith))

private def sample (n : ℕ) : ℚ := ((n : ℚ) + 2) / (2 * ((n : ℚ)^2 + n + 1))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a373163_c2.main) := by
  intro h
  have hbad := h 40 2 (by decide)
  rw [fwdDiff_iter_eq_sum_shift] at hbad
  norm_num only [show Even (40 : ℕ) by decide, Even.neg_pow, one_pow, one_mul,
    nsmul_eq_mul, mul_one] at hbad
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast] at hbad
  simp_rw [complement _ (Nat.le_add_right 2 _)] at hbad
  have hn : (∑ j ∈ Finset.range 41, (-1 : ℚ)^((40 : ℕ)-j) *
      ((40 : ℕ).choose j : ℚ) * sample (2+j)) < 0 := by
    norm_num [sample, Nat.choose_eq_fast_choose, Nat.fast_choose]
  have hn' : (∑ j ∈ Finset.range 41, (-1 : ℝ)^((40 : ℕ)-j) *
      ((40 : ℕ).choose j : ℝ) * (sample (2+j) : ℝ)) < 0 := by exact_mod_cast hn
  push_cast [sample] at hn'
  push_cast at hbad
  exact (not_lt_of_ge hbad) hn'
