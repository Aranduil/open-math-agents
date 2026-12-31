import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2
import Mathlib
-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R1.H2.R1.H2.R2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2.H1 := by
  intro p X hp
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self _), Finset.card_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  have := Nat.div_add_mod X (p ^ j)
  have := Nat.mod_lt X (pow_pos hp.pos j)
  have := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos j)).2
    (by linarith : X + X < (2 * (X / p ^ j) + 2) * p ^ j)
  split_ifs with h
  · omega
  · have := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos j)).2
      (by linarith : X + X < (2 * (X / p ^ j) + 1) * p ^ j)
    omega
