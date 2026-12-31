import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
-- Step BealConjecture.beal_conjecture.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1: hypothesis H1
-- Credit: @Cube-Oakley
-- This branch assumes p ≤ 150 and 197 ≤ p, so it is empty.
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro _ _ _ _ _ _ _ _ _ _ hle _ hge
  exfalso
  exact Nat.not_le.mpr (by decide : (150 : ℕ) < 197) (hge.trans hle)
