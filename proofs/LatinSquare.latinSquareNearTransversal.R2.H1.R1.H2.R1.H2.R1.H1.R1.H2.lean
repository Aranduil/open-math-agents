import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- An even order has remainder zero, independent of the Latin square. -/

theorem OMA.solution : OMA.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n h _ _ he
  exact (h (Nat.even_iff.mp he)).elim
