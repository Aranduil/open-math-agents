import OMAReductions.R_Erdos30_erdos_30_R3_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- A strictly negative exponent cannot also be positive. -/

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R3_H1_R1_H1_R1_H2_R1.H1 := by
  intro δ hneg hpos
  exact (lt_asymm hneg hpos).elim
