import OMAReductions.R_Erdos962_erdos_962_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos962.erdos_962.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1
-- Credit: @Cube-Oakley
-- This branch assumes d is both even and odd, so it is empty.

theorem OMA.solution : OMA.R_Erdos962_erdos_962_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro _ h0 h1
  exfalso
  exact h1 h0
