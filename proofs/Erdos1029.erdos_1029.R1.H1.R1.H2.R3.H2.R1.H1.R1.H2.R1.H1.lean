import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The parity assumptions alone are incompatible. -/

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro a N hzero hne
  exact (hne hzero).elim
