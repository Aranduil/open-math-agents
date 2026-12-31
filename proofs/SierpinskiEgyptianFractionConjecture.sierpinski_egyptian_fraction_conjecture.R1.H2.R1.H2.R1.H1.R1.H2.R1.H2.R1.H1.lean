import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
-- Step SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1
-- Credit: @Cube-Oakley
-- This branch assumes p ≤ 1200 and 18001 < p, so it is empty.
theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro _ _ hle _ _ hgt
  exfalso
  exact Nat.not_lt.mpr (by decide : (1200 : ℕ) ≤ 18001) (lt_of_lt_of_le hgt hle)
