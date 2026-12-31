import OMAReductions.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
-- Step Green37.green_37_lower_bound.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1
-- Credit: @Cube-Oakley
-- This branch assumes m is both even and odd, so it is empty.
theorem OMA.solution : OMA.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro _ h0 h1
  exfalso
  exact h1 h0
