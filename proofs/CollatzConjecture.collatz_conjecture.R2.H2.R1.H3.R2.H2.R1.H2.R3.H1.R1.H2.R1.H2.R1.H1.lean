import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro n h0 h1
  exact (h1 h0).elim
