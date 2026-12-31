import OMAReductions.R_Erdos236_erdos_236_R5_H2_R1_H2_R1_H2_R1
-- Step Erdos236.erdos_236.R5.H2.R1.H2.R1.H2.R1.H1: hypothesis H1
-- Credit: @Cube-Oakley
-- This branch assumes d is both even and odd, so it is empty.
theorem OMA.solution : OMA.R_Erdos236_erdos_236_R5_H2_R1_H2_R1_H2_R1.H1 := by
  intro _ _ h0 h1
  exfalso
  exact h1 h0
