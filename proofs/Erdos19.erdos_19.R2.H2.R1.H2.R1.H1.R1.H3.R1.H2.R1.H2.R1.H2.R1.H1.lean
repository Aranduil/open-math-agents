import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Credit: @huurou
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n L he ho
  exact (ho he).elim
