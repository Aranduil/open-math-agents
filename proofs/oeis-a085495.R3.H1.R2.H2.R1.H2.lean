import OMAReductions.R_oeis_a085495_R3_H1_R2_H2_R1

-- Credit: @huurou
theorem OMA.solution : OMA.R_oeis_a085495_R3_H1_R2_H2_R1.H2 := by
  intro n hlarge hcases
  exact False.elim (by omega)
