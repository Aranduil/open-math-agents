import OMAReductions.R_Erdos667_erdos_667_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The parity assumptions alone are incompatible. -/

theorem OMA.solution : OMA.R_Erdos667_erdos_667_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p q hzero hne
  exact (hne hzero).elim
