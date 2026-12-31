import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H4.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H4.R1.H4.R1.H2.R1
-- Credit: @huurou

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro n heven hodd
  exact False.elim (hodd heven)
