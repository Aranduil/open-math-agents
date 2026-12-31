import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- With no vertices the upper density bound forces zero edges,
while the strict lower density bound requires a positive edge count. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro V _ _ G hempty _ lo hi
  have : IsEmpty V := not_nonempty_iff.mp hempty
  have hz : Fintype.card V = 0 := Fintype.card_eq_zero
  simp only [hz, sq, Nat.zero_mul, Nat.mul_zero] at lo hi
  omega
