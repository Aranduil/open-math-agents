import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- The size bounds rule out this interval. -/

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro k m n lo _ _ hi
  omega
