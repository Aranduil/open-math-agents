import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2_H4_R1_H2_R1

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2_H4_R1_H2_R1.H1 := by
  intro _ _ h1 h2
  exact absurd h1 h2
