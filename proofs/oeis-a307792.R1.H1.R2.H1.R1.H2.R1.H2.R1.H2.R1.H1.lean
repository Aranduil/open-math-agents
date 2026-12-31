import OMAReductions.R_oeis_a307792_R1_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a307792.R1.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x0 h0 h1 h2
  exfalso
  norm_num at h2
  omega
