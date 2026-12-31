import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1

-- Credit: @huurou
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n heven hodd
  exact False.elim (hodd heven)
