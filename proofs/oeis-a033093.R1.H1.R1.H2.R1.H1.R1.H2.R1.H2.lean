import OMAReductions.R_oeis_a033093_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a033093.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a033093_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro x0 h0 h1
  exfalso
  omega
