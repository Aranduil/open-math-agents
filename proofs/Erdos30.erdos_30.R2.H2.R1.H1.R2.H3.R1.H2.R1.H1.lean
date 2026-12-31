import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R2_H3_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The interval for the exponent lies above zero. -/

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R2_H3_R1_H2_R1.H1 := by
  intro η hneg hpos
  exact False.elim (lt_irrefl η (hneg.trans hpos))
