import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The parity assumptions alone are incompatible. -/

theorem OMA.solution : OMA.R_LatinSquare_latinSquareNearTransversal_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k d hzero hne
  exact (hne hzero).elim
