import OMAStatements.S_mo_412640

open OMA.S_mo_412640

theorem OMA.solution : type_of% @OMA.S_mo_412640.main := by
  intro x L hL
  have hInt : (∫ y : ℝ in 0..L, Real.sin (x + y)) =
      Real.cos x - Real.cos (x + L) := by
    rw [intervalIntegral.integral_comp_add_left, integral_sin]
    simp
  rw [hInt, abs_div, abs_of_pos hL]
  apply (div_le_div_iff_of_pos_right hL).2
  calc
    |Real.cos x - Real.cos (x + L)| ≤ |Real.cos x| + |Real.cos (x + L)| :=
      abs_sub _ _
    _ ≤ 1 + 1 :=
      add_le_add (Real.abs_cos_le_one x) (Real.abs_cos_le_one (x + L))
    _ = 2 := by norm_num
