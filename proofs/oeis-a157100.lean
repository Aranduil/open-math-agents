import OMAStatements.S_oeis_a157100

open PowerSeries OMA.S_oeis_a157100

-- Credit: @caa1982 (first Lean proof, #22214), @czm111111 (shorter proof).
-- Source: https://oeis.org/A157100, recurrence by R. J. Mathar.

theorem OMA.solution : type_of% @OMA.S_oeis_a157100.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- Express the discriminant directly in terms of A.
  let B := 1-2*X*(1-X)*A
  let P : ℚ⟦X⟧ := 1-4*X+4*X^3
  have sq : B^2 = P := by
    have h := congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
    have u : constantCoeff (X*(1-X^2) : ℚ⟦X⟧) = 0 := by simp
    have e := congrArg (substAlgHom (HasSubst.of_constantCoeff_zero' u)) h
    simp only [map_add, map_mul, map_pow, map_one, map_X, substAlgHom_X, coe_substAlgHom] at e
    unfold B P A
    linear_combination 4*X*(1-X^2)*e
  have d := congrArg (coeff (m+4)) (show 2*P*d⁄dX ℚ B = d⁄dX ℚ P*B by
    rw [← sq]; simp; ring)
  have step (i : ℕ) : coeff i (X*d⁄dX ℚ A) = i * coeff i A := by
    cases i <;> simp [coeff_derivative, mul_comm]
  simp [B, P, ← map_ofNat C, add_mul, sub_mul, mul_add, mul_sub, mul_assoc,
    pow_succ, step, coeff_X] at d ⊢
  linarith only [d]