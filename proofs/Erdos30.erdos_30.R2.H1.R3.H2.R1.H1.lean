import OMAReductions.R_Erdos30_erdos_30_R2_H1_R3_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The exponent must satisfy two opposing strict inequalities. -/

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H1_R3_H2_R1.H1 := by
  intro δ hneg hpos
  exact (hneg.not_ge hpos.le).elim
