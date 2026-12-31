import OMAReductions.R_oeis_a136863_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The upper bound forces the quotient by 1000 to be at most one. -/

theorem OMA.solution : OMA.R_oeis_a136863_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro v j k t _ hv _ _ _ he _ ht
  have h : t ≤ 10 ^ k * t := Nat.le_mul_of_pos_left t (by positivity)
  omega
