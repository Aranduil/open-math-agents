import OMAReductions.R_oeis_a375575_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- A decimal digit is less than 10, incompatible with the strict lower bound of 150.. -/

theorem OMA.solution : OMA.R_oeis_a375575_R1_H2_R1_H1_R1.H2 := by
  intro d lo _ hi
  omega
