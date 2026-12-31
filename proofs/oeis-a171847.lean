import OMAStatements.S_oeis_a171847
-- Problem: A171847: Total area under all peakless Motzkin paths of length n (n>=0).
-- Upstream: formal-conjectures statements/oeis-a171847.lean:0 (declaration OMA.S_oeis_a171847.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

open PowerSeries

private theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a171847.main := by
  intro T G hT hG n hn
  have hP : (X^2*(X^2 - 3*X + 1)^2*(X^2 + X + 1)^2)*G^2 +
      ((X^2 - 3*X + 1)*(X^2 + X + 1)*(X^4 + 2*X^3 - X^2 + 2*X - 1))*G +
      (X^3*(2*X^2 - X + 2)) = 0 := by
    let L : ℚ⟦X⟧ := (1+X+X^2)*(1-3*X+X^2)
    have nz : L ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      simp [L] at hc
    apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    let R : ℚ⟦X⟧ := X^2*(T^2-1)
    linear_combination
      (-X^2*(X^2 - 3*X + 1)^2*(X^2 + X + 1)^2*(T^2*X^2 + T*X^2 - T*X + T + 1)) * hT +
      (((X^2 - 3*X + 1)*(X^2 + X + 1)*(X^4 + 2*X^3 - X^2 + 2*X - 1))*L + (X^2*(X^2 - 3*X +
        1)^2*(X^2 + X + 1)^2)*(G*L+R)) * hG
  -- Reduce implicit differentiation modulo the algebraic equation.
  have nz : ((2*X^2*(X^2 - 3*X + 1)^2*(X^2 + X + 1)^2)*G +
      ((X^2 - 3*X + 1)*(X^2 + X + 1)*(X^4 + 2*X^3 - X^2 + 2*X - 1)) : ℚ⟦X⟧) ≠ 0 := by
    have h0 : constantCoeff G = 0 := by simpa using congrArg constantCoeff hG
    intro h
    have hc := congrArg constantCoeff h
    norm_num [h0, map_ofNat] at hc
  have dp := congrArg (derivative ℚ) hP
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dp
  have r : X*(X^2 - 3*X + 1)^2*(X^2 - X + 1)*(X^2 + X + 1)^2 * derivative ℚ G =
      (-2*(X^2 - 3*X + 1)*(X^2 + X + 1)*(X^6 - 3*X^5 + 4*X^4 - 3*X^3 - 3*X + 1))*G +
      (2*X^3*(X^4 - 2*X^3 + 3*X^2 - 4*X + 5)) := by
    apply mul_left_cancel₀ nz
    linear_combination (X*(X^2 - 3*X + 1)^2*(X^2 - X + 1)*(X^2 + X + 1)^2) * dp -
      (2*(X^2 - 3*X + 1)*(X^2 + X + 1)*(3*X^6 - 7*X^5 + 2*X^4 - 3*X^3 + 2*X^2 + X - 1)) * hP
  have ode : (X - 5 * X ^ 2 + 7 * X ^ 3 - 6 * X ^ 4 + 13 * X ^ 5 - 11 * X ^ 6 + 13 * X ^ 7 - 6 * X ^ 8 + 7 * X ^ 9 - 5 * X ^ 10 + X ^ 11) * derivative ℚ G + (2 - 10 * X + 10 * X ^ 2 - 4 * X ^ 3 + 34 * X ^ 4 - 22 * X ^ 5 + 18 * X ^ 6 - 20 * X ^ 7 + 18 * X ^ 8 - 10 * X ^ 9 + 2 * X ^ 10) * G =
      10 * X ^ 3 - 8 * X ^ 4 + 6 * X ^ 5 - 4 * X ^ 6 + 2 * X ^ 7 := by
    linear_combination
      r
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  rcases m with _|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_X_pow, coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero, coeff_zero_eq_constantCoeff_apply] <;>
    linear_combination e
