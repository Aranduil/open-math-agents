import OMAReductions.R_oeis_a306224_R1

-- Step oeis-a306224.R1.H1: hypothesis H1 of reduction oeis-a306224.R1

/-! If f(n)^k <= n eventually for every k > 0, then log f(n) / log n -> 0: given eps pick k with 1/k < eps (exists_nat_one_div_lt), so (k) log f(n) <= log n bounds the ratio by 1/k; f(n) = 0 gives ratio 0. -/

open OMA.S_oeis_a306224 in
theorem OMA.solution : OMA.R_oeis_a306224_R1.H1 := by
  intro h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk0 := Nat.cast_pos.1 ((by positivity : (0 : ℝ) < 1 / ε).trans hk)
  filter_upwards [h (2 * k) (by omega), Filter.eventually_gt_atTop 1] with n hn h1
  have hl := Real.log_pos (by exact_mod_cast h1 : (1 : ℝ) < n)
  have h0 := Real.log_natCast_nonneg (a n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg h0 hl.le), div_lt_iff₀ hl]
  rw [div_lt_iff₀ hε] at hk
  have key : ((2 * k : ℕ) : ℝ) * Real.log (a n) ≤ Real.log n := by
    rcases (a n).eq_zero_or_pos with e | e
    · simp [e, hl.le]
    · rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hn)
  push_cast at key
  linarith [mul_le_mul_of_nonneg_left key hε.le, mul_nonneg (sub_nonneg.2 hk.le) h0, mul_pos hε hl]
