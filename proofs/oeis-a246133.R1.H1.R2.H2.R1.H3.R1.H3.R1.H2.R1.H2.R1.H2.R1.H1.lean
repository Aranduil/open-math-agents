import OMAReductions.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a246133.R1.H1.R2.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x0 h0 h1 h2 h3
  exfalso
  omega
