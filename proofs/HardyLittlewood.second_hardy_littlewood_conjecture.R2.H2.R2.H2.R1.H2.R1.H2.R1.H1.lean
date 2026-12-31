import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1

-- Credit: @huurou
theorem OMA.solution : OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro x y _ hx hy hyx
  have hsquare : 4761 ≤ y ^ 2 := Nat.pow_le_pow_left hy 2
  exact False.elim (by omega)
