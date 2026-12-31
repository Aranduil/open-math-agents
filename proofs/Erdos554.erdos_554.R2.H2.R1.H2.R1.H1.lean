import OMAReductions.R_Erdos554_erdos_554_R2_H2_R1_H2_R1
-- Step Erdos554.erdos_554.R2.H2.R1.H2.R1.H1: hypothesis H1
-- Credit: @Cube-Oakley
-- This branch assumes n % 2 = 0 and n % 2 ≠ 0, so it is empty.
theorem OMA.solution : OMA.R_Erdos554_erdos_554_R2_H2_R1_H2_R1.H1 := by
  intro _ h0 h1
  exfalso
  exact h1 h0
