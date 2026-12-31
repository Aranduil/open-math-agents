import OMAReductions.R_Erdos572_erdos_572_R3_H2_R1_H2_R1

-- Credit: @huurou
theorem OMA.solution : OMA.R_Erdos572_erdos_572_R3_H2_R1_H2_R1.H1 := by
  intro k _ heven hodd
  exact False.elim (hodd heven)
