import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Use the squared unused capacity to tighten the Cauchy–Schwarz estimate. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  intro v a c
  by_cases hac : a+c ≤ v*u
  swap
  · have hz : v*u-a-c = 0 := by omega
    simp [hz]
  let k (x : V) : ℤ := (v : ℤ)*(d x : ℤ)-a
  let j (y : V) : ℤ := (v : ℤ)*(d y : ℤ)-c
  let W := (∑ x ∈ S, k x*(f x : ℤ))+(∑ y ∈ T, j y*(g y : ℤ))
  let M := (∑ x ∈ S, k x^2)+(∑ y ∈ T, j y^2)
  have weighted : ((v : ℤ)*u-a-c)*(z : ℤ) ≤ W := by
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
    simpa only [← mul_sum, ← Nat.cast_sum, z, f, W] using bound
  have shifted : ((v : ℤ)*u-a-c)^2*(z : ℤ)^2 ≤ ((min (h*z) (C-L) : ℕ) : ℤ)*M := by
    have hs : (0 : ℤ) ≤ (v : ℤ)*u-a-c := by
      have hc : (a : ℤ)+c ≤ (v : ℤ)*u := by exact_mod_cast hac
      linarith only [hc]
    have hcauchy : W^2 ≤ M*((P : ℤ)+Q) := by
      simpa only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, W, M, P, Q, Nat.cast_sum, Nat.cast_pow] using
        sum_mul_sq_le_sq_mul_sq (S.disjSum T) (Sum.elim k j)
          (Sum.elim (fun x => (f x : ℤ)) (fun y => (g y : ℤ)))
    have hu : (P : ℤ)+Q ≤ ((min (h*z) (C-L) : ℕ) : ℤ) := by
      exact_mod_cast le_min upper capUpper
    have hm : 0 ≤ M := by dsimp [M]; positivity
    calc
      _ = (((v : ℤ)*u-a-c)*(z : ℤ))^2 := by ring
      _ ≤ W^2 := pow_le_pow_left₀ (mul_nonneg hs (by positivity)) weighted _
      _ ≤ M*((P : ℤ)+Q) := hcauchy
      _ ≤ M*((min (h*z) (C-L) : ℕ) : ℤ) := mul_le_mul_of_nonneg_left hu hm
      _ = _ := by ring
  have expand (U : Finset V) (e : ℕ) :
      (∑ x ∈ U, ((v : ℤ)*(d x : ℤ)-e)^2) =
        (v : ℤ)^2*(∑ x ∈ U, (d x : ℤ)^2)+(e : ℤ)^2*U.card-2*(v : ℤ)*((e : ℤ)*∑ x ∈ U, (d x : ℤ)) := by
    calc
      _ = ∑ x ∈ U, ((v : ℤ)^2*(d x : ℤ)^2+(e : ℤ)^2-(2*(v : ℤ)*(e : ℤ))*(d x : ℤ)) :=
        sum_congr rfl fun x _ => by ring
      _ = _ := by simp only [sum_sub_distrib, sum_add_distrib, sum_const, ← mul_sum, nsmul_eq_mul]; ring
  dsimp only [M, k, j] at shifted
  rw [expand, expand] at shifted
  rw [Nat.mul_sub]
  apply Nat.le_sub_of_add_le
  have habs : (↑(v*u-a-c) : ℤ) = (v : ℤ)*u-a-c := by
    rw [Nat.sub_sub, Nat.cast_sub hac, Nat.cast_add, Nat.cast_mul]
    ring
  have result : (↑(v*u-a-c) : ℤ)^2*(z : ℤ)^2 +
      ((min (h*z) (C-L) : ℕ) : ℤ)*(2*(v : ℤ)*((a : ℤ)*(∑ x ∈ S, (d x : ℤ))+(c : ℤ)*(∑ y ∈ T, (d y : ℤ)))) ≤
      ((min (h*z) (C-L) : ℕ) : ℤ)*((v : ℤ)^2*((∑ x ∈ S, (d x : ℤ)^2)+(∑ y ∈ T, (d y : ℤ)^2))+
        (a : ℤ)^2*S.card+(c : ℤ)^2*T.card) := by
    rw [habs]
    linarith only [shifted]
  exact_mod_cast result
