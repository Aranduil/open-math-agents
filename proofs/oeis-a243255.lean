import OMAStatements.S_oeis_a243255
-- Problem: A243255: Expansion of 1/2 - (1/2)*(sqrt((2*sqrt(-3*x^2 - 2*x + 1) + 3*x - 2)/x)).
-- Upstream: formal-conjectures statements/oeis-a243255.lean:0 (declaration OMA.S_oeis_a243255.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

open PowerSeries

private theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a243255.main := by
  intro T U G hT _ hU _ hG h0 n hn
  have hP : (X)*G^4 +
      (-2*X)*G^3 +
      (1)*G^2 +
      (X - 1)*G +
      (X) = 0 := by
    rw [show U = 1-2*G by linear_combination hG] at hU
    have nz : (16*X : ℚ⟦X⟧) ≠ 0 := by simp [X_ne_zero, ← map_ofNat (C : ℚ →+* _)]
    apply mul_left_cancel₀ nz
    linear_combination 4*hT + (2+2*T-3*X+X*(1-2*G)^2)*hU
  -- Reduce implicit differentiation modulo the algebraic equation.
  have nz : ((4*X)*G^3 +
      (-6*X)*G^2 +
      (2)*G +
      (X - 1) : ℚ⟦X⟧) ≠ 0 := by
    rw [coeff_zero_eq_constantCoeff_apply] at h0
    intro h
    have hc := congrArg constantCoeff h
    norm_num [h0, map_ofNat] at hc
  have dp := congrArg (derivative ℚ) hP
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dp
  have r : (X + 1)*(3*X - 1)*(21*X - 4) * derivative ℚ G =
      (-2*(9*X - 1))*G^3 +
      (3*(9*X - 1))*G^2 +
      (3*X - 7)*G +
      (-2*(3*X - 2)) := by
    apply mul_left_cancel₀ nz
    linear_combination ((X + 1)*(3*X - 1)*(21*X - 4)) * dp -
      (-72*G^2*X + 8*G^2 + 72*G*X - 8*G + 63*X^2 + 24*X - 19) * hP
  have dr := congrArg (derivative ℚ) r
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dr
  have ode : (4 * X ^ 2 - 65 * X ^ 3 + 291 * X ^ 4 - 207 * X ^ 5 - 567 * X ^ 6) * derivative ℚ (derivative ℚ G) + (6 * X - 76 * X ^ 2 + 336 * X ^ 3 - 216 * X ^ 4 - 1134 * X ^ 5) * derivative ℚ G + (12 * X - 48 * X ^ 2) * G =
      6 * X - 24 * X ^ 2 := by
    have hq : ((X + 1)*(3*X - 1)*(21*X - 4) : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ hq
    linear_combination
      (-X^2*(X + 1)*(3*X - 1)*(9*X - 1)*(21*X - 4)) * dr +
      (3*X*(162*G^2*X^3 - 36*G^2*X^2 + 2*G^2*X - 162*G*X^3 + 36*G*X^2 - 2*G*X + 189*X^4 + 36*X^3 + 27*X^2 -
        18*X + 2)) * r +
      (-6*X*(2*G - 1)*(9*X - 1)^3) * hP
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  rcases m with _|_|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_X_pow, coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero,
      coeff_zero_eq_constantCoeff_apply] <;>
    linear_combination e
