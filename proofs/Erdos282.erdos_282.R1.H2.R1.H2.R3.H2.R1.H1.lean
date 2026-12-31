import OMAReductions.R_Erdos282_erdos_282_R1_H2_R1_H2_R3_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Odd numerators have remainder one, including those not divisible by five. -/

theorem OMA.solution : OMA.R_Erdos282_erdos_282_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro a b ha _ _ _ _ _ hodd
  have h1 : a % 2 = 1 := Nat.odd_iff.mp hodd
  omega
