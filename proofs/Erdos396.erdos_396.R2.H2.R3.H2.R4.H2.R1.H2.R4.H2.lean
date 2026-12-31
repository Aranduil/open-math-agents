import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R4
import Mathlib

-- Shorter proof sent by @s618392, adapted from the merged proof of the same statement at Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R5.H2.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R4.H2 := by
  intro p q j hp hj h
  have hm : 0 < p ^ j := pow_pos hp.pos j
  by_contra hc
  push Not at hc
  have hq : q = p ^ j * (q / p ^ j) + q % p ^ j := (Nat.div_add_mod q (p ^ j)).symm
  have h2 : 2 * q = p ^ j * (2 * (q / p ^ j)) + 2 * (q % p ^ j) := by
    conv_lhs => rw [hq]
    ring
  have h3 : (2 * q) / p ^ j = 2 * (q / p ^ j) := by
    rw [h2, Nat.mul_add_div hm, Nat.div_eq_of_lt hc, add_zero]
  omega
