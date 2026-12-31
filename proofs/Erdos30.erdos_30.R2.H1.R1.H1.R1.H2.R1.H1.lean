import OMAReductions.R_Erdos30_erdos_30_R2_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- This Sidon set bound has an empty range of exponents. -/

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro δ hneg hpos
  exact False.elim ((not_lt_of_ge hpos.le) hneg)
