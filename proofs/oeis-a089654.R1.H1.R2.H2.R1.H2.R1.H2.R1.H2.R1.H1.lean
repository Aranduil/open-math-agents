import OMAReductions.R_oeis_a089654_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a089654.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a089654_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x0 h0 h1 h2 h3 h4
  exfalso
  try clear h0
  try clear h2
  try clear h3
  norm_num at h4
  omega
