import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Sum the crossing caps over edges and bound both crossing-degree moments. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ S T A _ d K J u
  dsimp only
  intro lower capS capT
  let b (x y : V) : ℕ := if A x y then 1 else 0
  let f (x : V) := ∑ y ∈ T, b x y
  let g (y : V) := ∑ x ∈ S, b x y
  let z := ∑ x ∈ S, f x
  let h := K+J-u
  let P := ∑ x ∈ S, f x^2
  let Q := ∑ y ∈ T, g y^2
  let M := (∑ x ∈ S, d x^2)+(∑ y ∈ T, d y^2)
  let W := (∑ x ∈ S, d x*f x)+(∑ y ∈ T, d y*g y)
  have edges : (∑ y ∈ T, g y) = z := sum_comm
  have linear (a c : V → ℕ) :
      (∑ x ∈ S, ∑ y ∈ T, (a x*b x y+c y*b x y)) =
        (∑ x ∈ S, a x*f x)+(∑ y ∈ T, c y*g y) := by
    simp only [sum_add_distrib, ← mul_sum, f]
    rw [sum_comm (s := S) (t := T)]
    simp only [← mul_sum, g]
  have weighted : u*z ≤ W := by
    have bound := sum_le_sum (s := S) fun x hx =>
      sum_le_sum (s := T) fun y hy => show u*b x y ≤ d x*b x y+d y*b x y by
        by_cases hxy : A x y
        · simpa [b, hxy] using lower x hx y hy hxy
        · simp [b, hxy]
    rw [linear] at bound
    simpa only [← mul_sum, z, f, W] using bound
  have upper : P+Q ≤ h*z := by
    have bound := sum_le_sum (s := S) fun x hx =>
      sum_le_sum (s := T) fun y hy => show f x*b x y+g y*b x y ≤ h*b x y by
        by_cases hxy : A x y
        · have h1 := lower x hx y hy hxy
          have h2 := capS x hx
          have h3 := capT y hy
          change d x+f x ≤ K at h2
          change d y+g y ≤ J at h3
          simp only [b, if_pos hxy, mul_one, h]
          omega
        · simp [b, hxy]
    rw [linear] at bound
    simpa only [← mul_sum, z, f, P, Q, ← pow_two] using bound
  change _ ∧ u^2*z ≤ h*M
  have balanced (U : Finset V) (a : V → ℕ) (hsum : (∑ x ∈ U, a x) = z) :
      z/U.card*(z+z%U.card)+z%U.card ≤ ∑ x ∈ U, a x^2 := by
    let q := z/U.card
    let r := z%U.card
    have hsplit : z = q*U.card+r := by
      simpa only [q, r, Nat.mul_comm U.card] using (Nat.div_add_mod z U.card).symm
    have point (x : V) : (2*q+1)*a x ≤ a x^2+q*(q+1) := by
      exact_mod_cast (show (2*(q:ℤ)+1)*(a x:ℤ) ≤ (a x:ℤ)^2+(q:ℤ)*((q:ℤ)+1) by
        by_cases hle : (a x:ℤ) ≤ (q:ℤ)
        · have prod := mul_nonneg (show 0 ≤ (q:ℤ)-(a x:ℤ) by omega)
              (show 0 ≤ (q:ℤ)+1-(a x:ℤ) by omega)
          nlinarith only [prod]
        · have prod := mul_nonneg (show 0 ≤ (a x:ℤ)-(q:ℤ) by omega)
              (show 0 ≤ (a x:ℤ)-((q:ℤ)+1) by omega)
          nlinarith only [prod])
    have total := sum_le_sum (s := U) fun x _ => point x
    rw [← mul_sum, hsum, sum_add_distrib, sum_const, nsmul_eq_mul] at total
    have value : q*(z+r)+r+U.card*(q*(q+1)) = (2*q+1)*z := by
      rw [hsplit]
      ring
    exact Nat.le_of_add_le_add_right (value.trans_le total)
  refine ⟨(Nat.add_le_add (balanced S f rfl) (balanced T g edges)).trans upper, ?_⟩
  · by_cases hz : z = 0
    · simp [hz]
    have cauchy : W^2 ≤ M*(P+Q) := by
      simpa only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, W, M, P, Q] using
        sum_mul_sq_le_sq_mul_sq (S.disjSum T) (Sum.elim d d) (Sum.elim f g)
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hz)
    calc
      _ = (u*z)^2 := by ring
      _ ≤ W^2 := Nat.pow_le_pow_left weighted 2
      _ ≤ M*(P+Q) := cauchy
      _ ≤ M*(h*z) := Nat.mul_le_mul_left _ upper
      _ = _ := by ring
