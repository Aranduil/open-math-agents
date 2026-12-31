import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R2.H2.R1.H2.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro x0 x1 h0 h1
  exfalso
  omega
