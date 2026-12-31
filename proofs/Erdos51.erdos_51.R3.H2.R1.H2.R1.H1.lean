import OMAReductions.R_Erdos51_erdos_51_R3_H2_R1_H2_R1

-- Credit: @huurou
theorem OMA.solution : OMA.R_Erdos51_erdos_51_R3_H2_R1_H2_R1.H1 := by
  intro k heven hodd
  exact False.elim (hodd heven)
