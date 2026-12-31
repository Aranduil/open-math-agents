import OMAReductions.R_oeis_a339676_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The upper bound retained by this branch is below the start of the interval. -/

theorem OMA.solution : OMA.R_oeis_a339676_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro n k hn _ _ hu
  omega
