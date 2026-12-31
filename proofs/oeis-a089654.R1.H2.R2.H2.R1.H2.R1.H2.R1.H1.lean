import OMAReductions.R_oeis_a089654_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The lower bound on the odd integer exceeds the whole range under consideration. -/

theorem OMA.solution : OMA.R_oeis_a089654_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn _ _ _ h
  have small : 2 * n + 1 ≤ 1277 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 1
  exact (not_lt_of_ge (small.trans (by decide +kernel : 1277 ≤ (2 : ℕ)^58 + 59))) h
