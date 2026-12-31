import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- The interval capped at 126 cannot overlap the range above 150. -/

theorem OMA.solution : OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro p lo _ _ _ hi
  omega
