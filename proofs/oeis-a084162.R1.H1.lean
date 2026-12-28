import OMAReductions.R_oeis_a084162_R1

theorem OMA.solution : OMA.R_oeis_a084162_R1.H1 := fun ⟨h1, h2⟩ => ⟨fun n => by
  have h := h1 n
  generalize S_oeis_a084162.endPrime n = x at *
  have := Real.natLog_le_logb x 3
  push_cast at this
  have : Real.logb 3 x ≤ Real.log x := div_le_self (Real.log_natCast_nonneg x) ((Real.le_log_iff_exp_le (by norm_num)).2 Real.exp_one_lt_three.le)
  have : (S_oeis_a084162.a n : ℝ) < 2 * (Nat.log 3 x : ℝ) ^ 2 := by exact_mod_cast h
  nlinarith [mul_self_le_mul_self (Nat.cast_nonneg (α := ℝ) (Nat.log 3 x)) (by linarith : (Nat.log 3 x : ℝ) ≤ Real.log x)], h2⟩
