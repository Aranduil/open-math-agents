import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The exponent in this branch would have to lie between zero and zero. -/

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro δ hneg hpos
  exact (lt_irrefl (0 : ℝ) (hpos.trans hneg)).elim
