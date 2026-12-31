import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Use separate crossing-degree shifts and the balanced integer bound in each part. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have linear (a c : V → ℕ) :
      (∑ x ∈ S, ∑ y ∈ T, (a x*b x y+c y*b x y)) =
        (∑ x ∈ S, a x*f x)+(∑ y ∈ T, c y*g y) := by
    simp only [sum_add_distrib, ← mul_sum, f]
    rw [sum_comm (s := S) (t := T)]
    simp only [← mul_sum, g]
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
  have balanced (U : Finset V) (a : V → ℕ) (z : ℕ) (hsum : (∑ x ∈ U, a x) = z) :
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
  let C := (∑ x ∈ S, (K-d x)^2)+(∑ y ∈ T, (J-d y)^2)
  let B (x a : ℕ) := x/a*(x+x%a)+x%a
  let L := B (K*S.card-(∑ x ∈ S, d x)-z) S.card+
    B (J*T.card-(∑ y ∈ T, d y)-z) T.card
  have reserve (U : Finset V) (a : V → ℕ) (k : ℕ)
      (hcap : ∀ x ∈ U, d x+a x ≤ k) (hsum : (∑ x ∈ U, a x) = z) :
      (∑ x ∈ U, a x^2)+B (k*U.card-(∑ x ∈ U, d x)-z) U.card ≤
        ∑ x ∈ U, (k-d x)^2 := by
    let r x := k-d x-a x
    have hr : (∑ x ∈ U, r x) = k*U.card-(∑ x ∈ U, d x)-z := by
      have total : (∑ x ∈ U, (r x+d x+a x)) = k*U.card := by
        calc
          _ = ∑ _ ∈ U, k := sum_congr rfl fun x hx => by
            have h := hcap x hx
            dsimp [r]
            omega
          _ = _ := by simp [Nat.mul_comm]
      rw [sum_add_distrib, sum_add_distrib, hsum] at total
      omega
    have low := balanced U r _ hr
    have high : (∑ x ∈ U, a x^2)+(∑ x ∈ U, r x^2) ≤ ∑ x ∈ U, (k-d x)^2 := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro x hx
      have eq : k-d x = a x+r x := by
        have h := hcap x hx
        dsimp [r]
        omega
      rw [eq]
      nlinarith only [Nat.zero_le (2*a x*r x)]
    exact (Nat.add_le_add_left low _).trans high
  have capUpper : P+Q ≤ C-L := by
    have a := reserve S f K capS rfl
    have b := reserve T g J capT sum_comm
    have total : P+Q+L ≤ C := by
      calc
        _ = _ + _ := by
          dsimp only [P, Q, L]
          ac_rfl
        _ ≤ _ := Nat.add_le_add a b
    omega
  refine ⟨?_, ?_⟩
  · exact (Nat.add_le_add (balanced S f z rfl) (balanced T g z sum_comm)).trans
      (le_min upper capUpper)
  intro v a c w e
  let k (x : V) : ℤ := (v : ℤ)*(d x : ℤ)-a
  let j (y : V) : ℤ := (v : ℤ)*(d y : ℤ)-c
  let H (x : V) : ℤ := (f x : ℤ)-w
  let J' (y : V) : ℤ := (g y : ℤ)-e
  let M := (∑ x ∈ S, k x^2)+(∑ y ∈ T, j y^2)
  let W := (∑ x ∈ S, k x*H x)+(∑ y ∈ T, j y*J' y)
  let C' := (∑ x ∈ S, H x^2)+(∑ y ∈ T, J' y^2)
  let E := min (h*z) (C-L)
  let left := v*u*z+w*a*S.card+e*c*T.card
  let right := (a+c)*z+v*(w*(∑ x ∈ S, d x)+e*(∑ y ∈ T, d y))
  let head := E+w^2*S.card+e^2*T.card
  let tail := 2*(w+e)*z
  change (left-((a+c)*z)-v*(w*(∑ x ∈ S, d x)+e*(∑ y ∈ T, d y)))^2 ≤
    (head-tail)*_
  rw [Nat.sub_sub]
  change (left-right)^2 ≤ _
  by_cases hra : right ≤ left
  swap
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hra), zero_pow (by decide)]
    exact Nat.zero_le _
  have zS : (∑ x ∈ S, (f x : ℤ)) = z := by exact_mod_cast (show ∑ x ∈ S, f x = z from rfl)
  have zT : (∑ y ∈ T, (g y : ℤ)) = z := by
    exact_mod_cast (show ∑ y ∈ T, g y = z from sum_comm)
  have weighted : ((v : ℤ)*u-a-c)*(z : ℤ) ≤
      (∑ x ∈ S, k x*(f x : ℤ))+(∑ y ∈ T, j y*(g y : ℤ)) := by
    have bound := sum_le_sum (s := S) fun x hx =>
      sum_le_sum (s := T) fun y hy => show
        ((v : ℤ)*u-a-c)*(b x y : ℤ) ≤ k x*(b x y : ℤ)+j y*(b x y : ℤ) by
        by_cases hxy : A x y
        · have hd : (u : ℤ) ≤ (d x : ℤ)+(d y : ℤ) := by
            exact_mod_cast lower x hx y hy hxy
          simp only [b, if_pos hxy, Nat.cast_one, mul_one, k, j]
          have scaled := mul_le_mul_of_nonneg_left hd (show (0 : ℤ) ≤ v by positivity)
          linarith only [scaled]
        · simp [b, hxy]
    have rightSum : (∑ x ∈ S, ∑ y ∈ T, j y*(b x y : ℤ)) =
        ∑ y ∈ T, j y*(g y : ℤ) := by
      rw [sum_comm]
      simp only [← mul_sum, ← Nat.cast_sum, g]
    simp only [sum_add_distrib] at bound
    rw [rightSum] at bound
    simpa only [← mul_sum, ← Nat.cast_sum, z, f] using bound
  have expand (U : Finset V) (a : V → ℤ) (v e : ℤ) :
      (∑ x ∈ U, (v*a x-e)^2) =
        v^2*(∑ x ∈ U, (a x)^2)+e^2*U.card-2*v*e*(∑ x ∈ U, a x) := by
    calc
      _ = ∑ x ∈ U, (v^2*(a x)^2+e^2-(2*v*e)*(a x)) :=
        sum_congr rfl fun x _ => by ring
      _ = _ := by simp only [sum_sub_distrib, sum_add_distrib, sum_const, ← mul_sum, nsmul_eq_mul]; ring
  have cauchy : W^2 ≤ M*C' := by
    simpa only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, W, M, C'] using
      sum_mul_sq_le_sq_mul_sq (S.disjSum T) (Sum.elim k j) (Sum.elim H J')
  have core : C' ≤ (head : ℤ)-tail := by
    have hp : (∑ x ∈ S, (f x : ℤ)^2)+(∑ y ∈ T, (g y : ℤ)^2) ≤ (E : ℤ) := by
      exact_mod_cast (show P+Q ≤ E from le_min upper capUpper)
    dsimp only [C', H, J']
    rw [show (∑ x ∈ S, ((f x : ℤ)-w)^2) =
        ∑ x ∈ S, ((1 : ℤ)*(f x : ℤ)-w)^2 by simp,
      show (∑ y ∈ T, ((g y : ℤ)-e)^2) =
        ∑ y ∈ T, ((1 : ℤ)*(g y : ℤ)-e)^2 by simp,
      expand, expand, zS, zT]
    simp only [head, tail, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith only [hp]
  have nonnegC : 0 ≤ C' := by dsimp [C']; positivity
  have ht : tail ≤ head := by exact_mod_cast (sub_nonneg.mp (nonnegC.trans core))
  have mix : (↑(left-right) : ℤ) ≤ W := by
    rw [Nat.cast_sub hra]
    dsimp only [W, H, J']
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    simp only [k, j, sub_mul, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at ⊢
    simp only [left, right, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
    simp only [k, j, sub_mul, sum_sub_distrib, ← mul_sum, zS, zT] at weighted ⊢
    linarith only [weighted]
  have hdM : M = ((v^2*((∑ x ∈ S, d x^2)+(∑ y ∈ T, d y^2))+
      a^2*S.card+c^2*T.card-2*v*(a*(∑ x ∈ S, d x)+c*(∑ y ∈ T, d y)) : ℕ) : ℤ) := by
    have nonnegM : 0 ≤ M := by dsimp [M]; positivity
    dsimp only [M, k, j] at nonnegM ⊢
    rw [expand, expand] at nonnegM ⊢
    have subOK : 2*v*(a*(∑ x ∈ S, d x)+c*(∑ y ∈ T, d y)) ≤
        v^2*((∑ x ∈ S, d x^2)+(∑ y ∈ T, d y^2))+a^2*S.card+c^2*T.card := by
      zify
      linarith only [nonnegM]
    rw [Nat.cast_sub subOK]
    push_cast
    ring
  have result : (↑(left-right) : ℤ)^2 ≤ (↑(head-tail) : ℤ)*M := by
    have hm : 0 ≤ M := by dsimp [M]; positivity
    calc
      _ ≤ W^2 := pow_le_pow_left₀ (by positivity) mix _
      _ ≤ M*C' := cauchy
      _ ≤ M*((head : ℤ)-tail) := mul_le_mul_of_nonneg_left core hm
      _ = _ := by rw [Nat.cast_sub ht]; ring
  rw [hdM] at result
  exact_mod_cast result
