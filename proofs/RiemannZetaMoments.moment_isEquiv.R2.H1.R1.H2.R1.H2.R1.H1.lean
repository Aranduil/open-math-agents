import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R2_H1_R1_H2_R1_H2_R1
-- Step RiemannZetaMoments.moment_isEquiv.R2.H1.R1.H2.R1.H2.R1.H1: hypothesis H1
-- Credit: @Cube-Oakley
-- This branch assumes k % 2 = 0 and k % 2 ≠ 0, so it is empty.
theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro _ h0 h1
  exfalso
  exact h1 h0
