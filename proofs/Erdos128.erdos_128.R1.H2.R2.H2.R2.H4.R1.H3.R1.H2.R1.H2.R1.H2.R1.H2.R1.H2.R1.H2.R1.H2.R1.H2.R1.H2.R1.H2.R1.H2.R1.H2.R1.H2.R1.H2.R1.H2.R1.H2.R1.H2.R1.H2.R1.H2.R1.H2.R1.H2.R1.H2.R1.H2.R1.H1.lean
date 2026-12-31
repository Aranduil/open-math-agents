import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Sum the nonnegative terms (r d − b)² (r d + 2 b) over the vertices. -/

open scoped BigOperators Finset
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V I _ _ _ f d Z hUpper r b
  dsimp only
  let S (i : I) := univ.filter fun x => f x = i
  let P := ∑ i : I, b i^2*(∑ x∈S i,d x)
  let Q := ∑ i : I, b i^3*#(S i)
  let J := ∑ x : V, d x^3
  have hP : P = ∑ x : V, b (f x)^2*d x := by
    dsimp only [P]
    simp_rw [mul_sum]
    rw [← sum_fiberwise univ f (fun x => b (f x)^2*d x)]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2]
  have hQ : Q = ∑ x : V, b (f x)^3 := by
    dsimp only [Q]
    simp_rw [mul_comm (_ ^ 3) (#(_ : Finset V)), ← smul_eq_mul, ← sum_const]
    rw [← sum_fiberwise univ f (fun x => b (f x)^3)]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2]
  have hLocal (x : V) : 3*r*(b (f x)^2*d x) ≤ r^3*d x^3+2*b (f x)^3 := by
    have h : 0 ≤ ((r : ℤ)*(d x : ℤ)-(b (f x) : ℤ))^2 *
        ((r : ℤ)*(d x : ℤ)+2*(b (f x) : ℤ)) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    zify
    linarith only [h]
  have hCubic : 3*r*P ≤ r^3*J+2*Q := by
    rw [hP, hQ]
    simp only [J, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ => hLocal x
  change J≤Z at hUpper
  change 6*r*P≤2*r^3*Z+4*Q
  have hScaled := Nat.mul_le_mul_left (2*r^3) hUpper
  linarith only [hScaled, hCubic]
