import OMAStatements.S_oeis_a103138

open OMA.S_oeis_a103138 PowerSeries
open Finset hiding mk

private def S : ℤ⟦X⟧ := mk 1

private theorem coeffS (m n : ℕ) :
    coeff m (S^(n+1)) = ((m+n).choose n : ℤ) := by
  induction n generalizing m with
  | zero => simp [S]
  | succ n ih =>
    rw [pow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (S^(n+1))*coeff j S)]
    have sc (j) : coeff j S = 1 := by simp [S]
    simp only [ih, sc, mul_one]
    rw [← Nat.cast_sum, Nat.sum_range_add_choose, Nat.add_assoc]

-- The defining sum is obtained by substituting X/(1-X)^2 into the Catalan series.
private theorem schroeder_eq : (1+X)*sNeg + X*sNeg^2 = 1 := by
  let g := X*S^2
  have hs := HasSubst.of_constantCoeff_zero' (show constantCoeff g = 0 by simp [g])
  let cat := map (Nat.castRingHom ℤ) catalanSeries
  let T : ℤ⟦X⟧ := substAlgHom hs cat
  have ht : T^2*g + 1 = T := by
    have c := congrArg (map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
    simp only [map_add, map_mul, map_one, map_pow, map_X] at c
    simpa only [map_add, map_mul, map_pow, map_one, substAlgHom_X] using
      congrArg (substAlgHom hs) c
  have coeffST (n : ℕ) : coeff n (T*S) = (schroeder n : ℤ) := by
    unfold T
    rw [eq_X_pow_mul_shift_add_trunc (n+1) cat, map_add,
      map_mul (substAlgHom (R := ℤ) hs), map_pow,
      substAlgHom_X, add_mul, map_add]
    have tail (U : ℤ⟦X⟧) : coeff n (g^(n+1)*U*S) = 0 := by
      simp [g, mul_pow, mul_assoc, coeff_X_pow_mul']
    rw [tail, zero_add, substAlgHom_coe]
    change coeff n ((trunc (n+1) cat).eval₂ C g*S) = _
    rw [eval₂_trunc_eq_sum_range, sum_mul, map_sum, schroeder, Nat.cast_sum]
    apply sum_congr rfl
    intro k hk
    have le : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    unfold cat
    rw [coeff_map, catalanSeries_coeff, mul_assoc, coeff_C_mul]
    unfold g
    rw [mul_pow, mul_assoc, ← pow_mul, ← pow_succ, coeff_X_pow_mul', if_pos le, coeffS,
      show n-k+2*k = n+k by omega, Nat.choose_symm_of_eq_add (show n+k = 2*k+(n-k) by omega)]
    simp
  have eq : sNeg = rescale (-1) (T*S) := by ext; simp only [sNeg, coeff_mk, coeff_rescale, coeffST]
  have pos : (1-X)*(T*S) - X*(T*S)^2 = 1 := by
    unfold g at ht
    have inv : S*(1-X) = 1 := mk_one_mul_one_sub_eq_one ℤ
    linear_combination T*inv - ht
  rw [eq]
  simpa [rescale_neg_one_X] using congrArg (rescale (-1)) pos

theorem OMA.solution : type_of% @OMA.S_oeis_a103138.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let U := X*sNeg
  have quad : U^2+(1+X)*U = X := by
    unfold U
    linear_combination X*schroeder_eq
  have lin : gf = (2+X)*U-X := by
    change (1-U)*U = _
    linear_combination -quad
  let B := 2*U+1+X
  let P : ℤ⟦X⟧ := 1+6*X+X^2
  have sq : B^2 = P := by unfold B P; linear_combination 4*quad
  have ode : 2*P*d⁄dX ℤ B = d⁄dX ℤ P * B := by rw [← sq]; simp; ring
  have e : (2+13*X+8*X^2+X^3)*d⁄dX ℤ gf-(7+11*X+2*X^2)*gf = 2-6*X := by
    rw [lin]
    simp [B, P, ← map_ofNat C, -eq_intCast] at ode ⊢
    simp at ode ⊢
    apply mul_left_cancel₀ (show (4 : ℤ⟦X⟧) ≠ 0 by intro h; simpa [← map_ofNat C, -eq_intCast] using congrArg constantCoeff h)
    linear_combination (2+X)^2*ode
  have deriv (j : ℕ) : coeff j (X*d⁄dX ℤ gf) = (j : ℤ)*a j := by
    cases j <;> simp [coeff_derivative, a, mul_comm]
  have h := congrArg (coeff (m+2)) e
  simp [← map_ofNat C, -eq_intCast, add_mul, pow_succ, mul_assoc, deriv, coeff_derivative] at h
  simp [a] at h ⊢
  linarith only [h]