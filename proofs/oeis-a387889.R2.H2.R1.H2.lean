import OMAReductions.R_oeis_a387889_R2_H2_R1

-- Step oeis-a387889.R2.H2.R1.H2: hypothesis H2 of reduction oeis-a387889.R2.H2.R1
-- Credit: @huurou

theorem OMA.solution : OMA.R_oeis_a387889_R2_H2_R1.H2 := by
  intro g hg hcases
  exfalso
  rcases hcases with rfl | rfl | rfl <;> omega
