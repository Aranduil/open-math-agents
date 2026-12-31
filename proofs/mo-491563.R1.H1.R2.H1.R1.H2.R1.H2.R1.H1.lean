import OMAReductions.R_mo_491563_R1_H1_R2_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_mo_491563_R1_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_mo_491563_R1_H1_R2_H1_R1_H2_R1_H2_R1.H1
  intros
  exfalso
  first | omega | linarith
