import OMAReductions.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H2_R1_H1_R1_H1_R1

-- Credit: @huurou
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro n hlarge _ hsmall
  exact False.elim (by omega)
