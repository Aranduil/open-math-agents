import OMAStatements.S_oeis_a164586
open PowerSeries OMA.S_oeis_a164586

theorem OMA.solution : type_of% @OMA.S_oeis_a164586.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have sq : S^2 = R := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow,
      sq (PowerSeries.binomialSeries ℚ _), ← binomialSeries_add,
      show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, binomialSeries_nat, pow_one,
      map_add, map_one, substAlgHom_X]
    ring
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = F
  have h := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 e.symm
  -- Factor R into two cubics. This absorbs a denominator into the square root.
  let B : ℚ⟦X⟧ := 1-2*X-2*X^2-X^3
  let U : ℚ⟦X⟧ := 1+2*X+2*X^2-X^3
  let T := 1+2*(1+X)*F
  have a : B*T = S := by unfold B T; linear_combination h
  have b : B*T^2 = U := by
    apply mul_left_cancel₀ (a := B)
    · intro hz; simpa [B] using congrArg constantCoeff hz
    rw [← mul_assoc, ← pow_two, ← mul_pow, a, sq]
    unfold R U B
    ring
  have d : 2*B*U*d⁄dX ℚ T + (U*d⁄dX ℚ B-B*d⁄dX ℚ U)*T = 0 := by
    rw [← b]; simp; ring
  have c := congrArg (coeff (k+7)) d
  simp [B, U, T, ← map_ofNat C, add_mul, sub_mul, mul_add, mul_sub,
    mul_assoc, pow_succ, coeff_derivative, coeff_X] at c ⊢
  linear_combination c/4