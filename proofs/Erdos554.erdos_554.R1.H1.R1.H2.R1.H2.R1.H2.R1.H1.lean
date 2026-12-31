import OMAReductions.R_Erdos554_erdos_554_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The parity assumptions alone are incompatible. -/

theorem OMA.solution : OMA.R_Erdos554_erdos_554_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hzero hne
  exact (hne hzero).elim
