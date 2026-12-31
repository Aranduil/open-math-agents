import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R2_H1_R1_H1_R1_H2_R1

-- Step RiemannZetaMoments.moment_isEquiv.R2.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction RiemannZetaMoments.moment_isEquiv.R2.H1.R1.H1.R1.H2.R1
-- Credit: @doncan-orozco

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro k h0 h1
  exact absurd h0 h1
