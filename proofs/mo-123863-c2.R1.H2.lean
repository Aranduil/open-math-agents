import OMAReductions.R_mo_123863_c2_R1

theorem OMA.solution : OMA.R_mo_123863_c2_R1.H2 := by
  intro n hn
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      one_div_mul_cancel hn_ne, Real.rpow_one]
