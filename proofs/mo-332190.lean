import OMAStatements.S_mo_332190

-- Credit: @yhay81

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332190.main) := by
  rintro ⟨C, hpos, h⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / C 8 + 2)
  have := one_div_pos.2 (hpos 8)
  have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have := Real.sqrt_nonneg 2
  have : 2 < N := by exact_mod_cast (by linarith : (2:ℝ) < N)
  have key := h (N + √2)⁻¹ (N ^ 2 - 2) (-2 * N) 1 (by nlinarith : (0:ℤ) < N ^ 2 - 2).ne' (by simp) (irrational_sqrt_two.natCast_add N).inv (by push_cast; field_simp; nlinarith) 0 1 one_pos (by simp)
  rw [show (-2 * (N:ℤ)) ^ 2 - 4 * ((N:ℤ) ^ 2 - 2) * 1 = 8 by ring] at key
  simp [abs_of_pos (show (0:ℝ) < N + √2 by positivity)] at key
  linarith [(lt_inv_comm₀ (hpos 8) (by positivity)).1 key, one_div (C 8)]
