import OMAReductions.R_mo_91375_R1

-- Step mo-91375.R1.H1: hypothesis H1 of reduction mo-91375.R1

/-! isLittleO_iff: for c > 0 pick j with c * log 2 * j > 1; Nat.log 2 k * log 2 <= log k turns j * leastTerms k <= k * Nat.log 2 k into leastTerms k <= c * k * log k. -/

open OMA.S_mo_91375 in
theorem OMA.solution : OMA.R_mo_91375_R1.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hl2 := Real.log_pos one_lt_two
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / (c * Real.log 2))
  filter_upwards [h j (Nat.cast_pos.1 ((by positivity : (0 : ℝ) < 1 / (c * Real.log 2)).trans hj)),
    Filter.eventually_ge_atTop 1] with k hk h1
  rw [div_lt_iff₀ (by positivity)] at hj
  have hlog := Real.log_le_log (by positivity)
    (show (2 : ℝ) ^ Nat.log 2 k ≤ k by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  rw [Real.log_pow] at hlog
  have hk' : (j : ℝ) * leastTerms k ≤ k * Nat.log 2 k := by exact_mod_cast hk
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg k))]
  linarith [mul_nonneg (sub_nonneg.2 hj.le) (Nat.cast_nonneg (α := ℝ) (leastTerms k)),
    mul_le_mul_of_nonneg_right hk' (mul_pos hc hl2).le,
    mul_le_mul_of_nonneg_left hlog (mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) k))]
