import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @bigdegenenergy for the first proof in #412469.
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
-- Credit: @sashaMSU
-- Source: the two-sided deficit argument in #410516.
-- Sum each deficit only over incident edges, then use the two degree maxima.

open Finset in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V G A B C r T s t g w m k hG hB hC
  have row (x : V) (hx : x ∈ B) :
      (s+t-A.card)*(C.filter (g x)).card ≤
        m*(s-w x) + ∑ y ∈ C, if g y x then t-w y else 0 := by
    have h := sum_le_sum (s := C.filter (g x)) (fun y hy =>
      show s+t-A.card ≤ (s-w x)+(t-w y) by
        have hw : w x + w y ≤ A.card :=
          crossDegree_add_le G hG A (mem_filter.mp hy).2
        omega)
    rw [sum_const, smul_eq_mul, mul_comm, sum_add_distrib, sum_const, smul_eq_mul] at h
    apply h.trans
    have hm : (C.filter (g x)).card ≤ m := le_sup
      (f := fun z => (C.filter (g z)).card) hx
    apply add_le_add (Nat.mul_le_mul_right _ hm)
    rw [sum_filter]
    exact sum_le_sum fun y _ => le_of_eq (if_congr (G.adj_comm x y) rfl rfl)
  have col (y : V) (hy : y ∈ C) :
      (∑ x ∈ B, if g y x then t-w y else 0) ≤ k*(t-w y) := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (le_sup (f := fun z => (B.filter (g z)).card) hy)
  have h := sum_le_sum row
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_comm (s := B) (t := C)] at h
  have h' := sum_le_sum col
  rw [← mul_sum] at h'
  linarith only [h, h', Nat.mul_le_mul_left m hB, Nat.mul_le_mul_left k hC]
