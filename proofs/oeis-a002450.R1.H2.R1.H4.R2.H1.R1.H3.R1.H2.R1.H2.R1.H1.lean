import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R2_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- There is no representative of this residue in the stated interval. -/

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H4_R2_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ hr
  omega
