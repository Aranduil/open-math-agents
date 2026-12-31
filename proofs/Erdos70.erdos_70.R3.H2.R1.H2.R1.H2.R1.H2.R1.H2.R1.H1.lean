import OMAReductions.R_Erdos70_erdos_70_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The parity assumptions alone are incompatible. -/

theorem OMA.solution : OMA.R_Erdos70_erdos_70_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hzero hne
  exact (hne hzero).elim
