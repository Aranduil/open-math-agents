import OMAStatements.S_oeis_a093525

theorem OMA.solution : type_of% @OMA.S_oeis_a093525.main := by
  dsimp only
  have := Real.pi_gt_d2
  have := Real.pi_lt_d2
  have : (0.017394 : ℝ) < 13 / 720 - Real.pi ^ 2 / 15015 := by nlinarith
  have : 13 / 720 - Real.pi ^ 2 / 15015 < (0.0174 : ℝ) := by nlinarith
  refine ⟨by linarith, fun n _ _ => ?_⟩
  rw [abs_of_neg (by linarith), lt_abs]
  rcases (by omega : 58 ≤ n ∨ 0 < n ∧ n ≤ 56 ∨ n < 0) with h | ⟨h, h'⟩ | h
  · have : 1 / (n : ℝ) ≤ 1 / 58 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
    left; linarith
  · have : 1 / 56 ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le (by exact_mod_cast h) (by exact_mod_cast h')
    right; linarith
  · have : 1 / (n : ℝ) < 0 := one_div_neg.2 (by exact_mod_cast h)
    left; linarith
