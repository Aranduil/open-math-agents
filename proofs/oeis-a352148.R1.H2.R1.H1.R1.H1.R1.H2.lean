import OMAReductions.R_oeis_a352148_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! This split retains the upper bound for a single decimal digit. -/

theorem OMA.solution : OMA.R_oeis_a352148_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro d M root h _ _ hd
  omega
