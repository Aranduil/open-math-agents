import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Sum the unused degree cap and the endpoint degree lower bound over the residual colors. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ S T A _ d L K u
  dsimp only
  intro minimum lower capS capT
  let b (x y : V) : ℕ := if A x y then 1 else 0
  let f (x : V) := ∑ y ∈ T, b x y
  let g (y : V) := ∑ x ∈ S, b x y
  let z := ∑ x ∈ S, f x
  let W := (∑ x ∈ S, d x*f x)+(∑ y ∈ T, d y*g y)
  have columnSum : (∑ y ∈ T, g y) = z := sum_comm
  have lowerSum : u*z ≤ W := by
    have h := sum_le_sum (s := S) fun x hx =>
      sum_le_sum (s := T) fun y hy => show u*b x y ≤ d x*b x y+d y*b x y by
        by_cases hxy : A x y
        · simpa [b, hxy] using lower x hx y hy hxy
        · simp [b, hxy]
    simp only [sum_add_distrib, ← mul_sum] at h
    rw [show (∑ x ∈ S, ∑ y ∈ T, d y*b x y) =
      ∑ y ∈ T, ∑ x ∈ S, d y*b x y from sum_comm] at h
    simpa only [← mul_sum, W, z, f, g] using h
  have weightedCap (U : Finset V) (j : V → ℕ) (h : ∀ x ∈ U, d x+j x≤K) :
      (∑ x ∈ U, d x^2)+(∑ x ∈ U, d x*j x) +
        L*(K*U.card-(∑ x ∈ U, d x)-(∑ x ∈ U, j x)) ≤ K*(∑ x ∈ U, d x) := by
    let gap (x : V) := K-(d x+j x)
    have total : (∑ x ∈ U, d x)+(∑ x ∈ U, j x)+(∑ x ∈ U, gap x) = K*U.card := by
      simp only [← sum_add_distrib, ← Nat.nsmul_eq_mul, mul_comm K U.card, ← sum_const]
      exact sum_congr rfl fun x hx => Nat.add_sub_of_le (h x hx)
    have gapSum : K*U.card-(∑ x ∈ U, d x)-(∑ x ∈ U, j x) = ∑ x ∈ U, gap x := by
      omega
    rw [gapSum]
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x hx => calc
      d x^2 + d x*j x + L*gap x ≤ d x^2 + d x*j x + d x*gap x :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (minimum x)) _
      _ = K*d x := by
        have hg : d x+j x+gap x = K := Nat.add_sub_of_le (h x hx)
        rw [← hg]
        ring
  have boundS : (∑ x ∈ S, d x)+(∑ x ∈ S, f x) ≤ K*S.card := by
    rw [← sum_add_distrib, mul_comm K S.card, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum capS
  have boundT : (∑ y ∈ T, d y)+(∑ y ∈ T, g y) ≤ K*T.card := by
    rw [← sum_add_distrib, mul_comm K T.card, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum capT
  have gapAdd : K*(S.card+T.card)-(∑ x ∈ S,d x)-(∑ y ∈ T,d y)-2*z =
      (K*S.card-(∑ x ∈ S,d x)-(∑ x ∈ S,f x)) +
      (K*T.card-(∑ y ∈ T,d y)-(∑ y ∈ T,g y)) := by
    rw [mul_add, columnSum]
    change (∑ x ∈ S,d x)+z≤K*S.card at boundS
    rw [columnSum] at boundT
    change _ = (K*S.card-(∑ x ∈ S,d x)-z)+(K*T.card-(∑ y ∈ T,d y)-z)
    omega
  change u*z+(∑ x∈S,d x^2)+(∑ y∈T,d y^2)+
    L*(K*(S.card+T.card)-(∑ x∈S,d x)-(∑ y∈T,d y)-2*z) ≤
    K*((∑ x∈S,d x)+(∑ y∈T,d y))
  rw [gapAdd, mul_add L, mul_add K]
  have hS := weightedCap S f capS
  have hT := weightedCap T g capT
  dsimp only [W] at lowerSum
  omega
