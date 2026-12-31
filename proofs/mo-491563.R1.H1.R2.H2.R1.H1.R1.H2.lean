import OMAReductions.R_mo_491563_R1_H1_R2_H2_R1_H1_R1

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_491563_R1_H1_R2_H2_R1_H1_R1.H2 := by
  intro n _ _ _ hle hgt
  exfalso
  omega
