import OMAReductions.R_oeis_a386928_R1_H3_R1_H2_R1_H1_R1_H1_R1

-- Step oeis-a386928.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a386928_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro x0 h0 h1 h2
  exfalso
  try clear h1
  omega
