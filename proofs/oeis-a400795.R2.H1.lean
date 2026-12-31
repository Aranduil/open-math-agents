import OMAReductions.R_oeis_a400795_R2

open Filter

theorem OMA.solution : OMA.R_oeis_a400795_R2.H1 := by
  rintro ⟨hi, h⟩
  refine ⟨hi, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N₀, hN⟩ := h (2 * M)
  refine ⟨N₀ + 1, fun N hn => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hb := (Nat.cast_le (α := ℝ)).2 (hN N (by omega))
  push_cast at hb
  rw [div_lt_iff₀ hε] at hM
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hN0]
  linarith [mul_nonneg (sub_nonneg.2 hM.le) (Nat.cast_nonneg (α := ℝ) (OMA.S_oeis_a400795.initialCount N)),
    mul_le_mul_of_nonneg_left hb hε.le, mul_pos hε hN0]
