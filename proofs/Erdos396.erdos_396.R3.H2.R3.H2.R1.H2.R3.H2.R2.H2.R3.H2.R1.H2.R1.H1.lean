import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R3_H2_R1_H2_R1
import Mathlib
-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R2.H2.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R2.H2.R3.H2.R1.H2.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R3_H2_R1_H2_R1.H1 := by
  intro p X hp
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  exact le_of_eq (by simp only [two_mul]; rfl)
