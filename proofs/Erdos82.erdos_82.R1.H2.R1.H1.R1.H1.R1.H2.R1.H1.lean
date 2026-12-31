import OMAReductions.R_Erdos82_erdos_82_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The parity assumptions alone are incompatible. -/

theorem OMA.solution : OMA.R_Erdos82_erdos_82_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro M hzero hne
  exact (hne hzero).elim
