import OMAReductions.R_oeis_a376338_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a376338.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a376338_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro x0 x1 h0 h1
  exfalso
  omega
