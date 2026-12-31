import OMAReductions.R_Erdos86_erdos_86_R2_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The tolerance in this branch would have both strict signs. -/

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro ε hneg hpos
  exact (lt_asymm hneg hpos).elim
