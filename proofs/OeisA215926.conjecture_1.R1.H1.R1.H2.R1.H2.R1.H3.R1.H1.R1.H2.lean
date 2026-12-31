import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
-- Step OeisA215926.conjecture_1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2: hypothesis H2
-- Credit: @Cube-Oakley
-- This branch assumes 150 < k and k ≤ 6, so it is empty.
theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro _ _ hgt _ _ hle
  exfalso
  exact Nat.not_lt.mpr (by decide : (6 : ℕ) ≤ 150) (lt_of_lt_of_le hgt hle)
