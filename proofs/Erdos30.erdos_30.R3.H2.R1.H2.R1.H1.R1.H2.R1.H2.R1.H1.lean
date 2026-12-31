import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @huurou
theorem OMA.solution : OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro ε hneg hnotneg
  exact False.elim (hnotneg hneg)
