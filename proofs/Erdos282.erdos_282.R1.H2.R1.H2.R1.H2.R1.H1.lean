import OMAReductions.R_Erdos282_erdos_282_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Odd a rules out the even case in the branch where 3 does not divide a. -/

theorem OMA.solution : OMA.R_Erdos282_erdos_282_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b ha _ _ _ _ _ ho
  exact (Nat.not_even_iff_odd.mpr ho (Nat.even_iff.mpr ha)).elim
