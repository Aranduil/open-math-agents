import OMAReductions.R_oeis_a386888_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- Every candidate would have to exceed 905 and be at most 150. -/

theorem OMA.solution : OMA.R_oeis_a386888_R1_H1_R1_H1_R1.H1 := by
  intro n hi _ lo
  omega
