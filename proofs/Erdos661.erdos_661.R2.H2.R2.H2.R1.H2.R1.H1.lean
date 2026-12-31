import OMAReductions.R_Erdos661_erdos_661_R2_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The tolerance in this branch would have both strict signs. -/

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro ε hneg hpos
  exact (lt_asymm hneg hpos).elim
