import OMAReductions.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- The size bounds rule out this interval. -/

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro a p m lo _ _ hi
  omega
