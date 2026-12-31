import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R4.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro x0 x1 h0 h1
  exfalso
  omega
