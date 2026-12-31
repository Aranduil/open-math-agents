import OMAReductions.R_Erdos979_erdos_979_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos979.erdos_979.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1
-- Credit: @Cube-Oakley
-- This branch assumes M is both even and odd, so it is empty.

theorem OMA.solution : OMA.R_Erdos979_erdos_979_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro _ _ h0 h1
  exfalso
  exact h1 h0
