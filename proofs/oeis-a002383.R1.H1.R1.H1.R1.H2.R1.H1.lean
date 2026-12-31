import OMAReductions.R_oeis_a002383_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The inherited lower bound already exceeds the endpoint of this interval. -/

theorem OMA.solution : OMA.R_oeis_a002383_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p b c r _ hp _ hlarge
  omega
