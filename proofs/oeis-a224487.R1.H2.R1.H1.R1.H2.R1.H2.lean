import OMAReductions.R_oeis_a224487_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a224487.R1.H2.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a224487_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro x0 h0 h1
  exfalso
  omega
