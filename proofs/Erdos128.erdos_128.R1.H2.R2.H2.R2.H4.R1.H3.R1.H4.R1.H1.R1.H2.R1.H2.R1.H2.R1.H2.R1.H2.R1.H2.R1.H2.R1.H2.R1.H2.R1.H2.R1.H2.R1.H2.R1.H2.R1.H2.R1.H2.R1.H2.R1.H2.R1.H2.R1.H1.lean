import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @sashaMSU

open Finset in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V G A B C r T s t g w hG hB hC
  have pair (x y : V) :
      (if g x y then s+t-A.card else 0) ≤ (s-w x)+(t-w y) := by
    split
    · rename_i h
      have hw : w x + w y ≤ A.card := crossDegree_add_le G hG A h
      omega
    · exact Nat.zero_le _
  have row (x : V) :
      (s+t-A.card)*(C.filter (g x)).card ≤
        C.card*(s-w x) + ∑ y ∈ C, (t-w y) := by
    have h := sum_le_sum (s := C) fun y _ => pair x y
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, sum_add_distrib,
      sum_const, smul_eq_mul] at h
    exact h
  have h := sum_le_sum (s := B) fun x _ => row x
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at h
  linarith only [h, Nat.mul_le_mul_left C.card hB, Nat.mul_le_mul_left B.card hC]
