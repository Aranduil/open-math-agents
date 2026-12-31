import OMAReductions.R_Erdos282_erdos_282_R1_H2_R1_H1_R3_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The parity split conflicts with the even numerator in the modulus 5 branch. -/

theorem OMA.solution : OMA.R_Erdos282_erdos_282_R1_H2_R1_H1_R3_H2_R1.H2 := by
  intro a b h _ _ _ _ _ he
  exact (h (Nat.even_iff.mp he)).elim
