import OMAStatements.S_oeis_a134424

open PowerSeries

private theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a134424.main := by
  intro T G hT hG n hn
  let D : ℚ⟦X⟧ := (1 + X - X ^ 2) * (1 - 3 * X - X ^ 2)
  let U : ℚ⟦X⟧ := 1 + X ^ 2
  let B : ℚ⟦X⟧ := 1 - X - X ^ 2
  have step : U * B * T = D * G + U := by
    dsimp [U, B, D]
    linear_combination (1 + X ^ 2) * hT - hG
  have eliminated : X ^ 2 * (D * G + U) ^ 2 = B ^ 2 * U * D * G := by
    rw [← step]
    dsimp [U, B, D]
    linear_combination -((1 - X - X ^ 2) ^ 2 * (1 + X ^ 2)) * hG
  have hP : (X ^ 2 + 2 * X ^ 4 + X ^ 6 : ℚ⟦X⟧) +
      (-1 + 4 * X + 3 * X ^ 2 - 16 * X ^ 3 - 5 * X ^ 4 - 5 * X ^ 6 +
        16 * X ^ 7 + 3 * X ^ 8 - 4 * X ^ 9 - X ^ 10) * G +
      (X ^ 2 - 4 * X ^ 3 - 6 * X ^ 4 + 24 * X ^ 5 + 19 * X ^ 6 -
        24 * X ^ 7 - 6 * X ^ 8 + 4 * X ^ 9 + X ^ 10) * G ^ 2 = 0 := by
    dsimp [U, B, D] at eliminated
    linear_combination eliminated
  -- Reduce implicit differentiation modulo the algebraic equation.
  have nz : ((2*X^2*(X^2 - X - 1)^2*(X^2 + 3*X - 1)^2)*G +
      (-(X^2 + 1)*(X^2 - X - 1)*(X^2 + 3*X - 1)*(X^4 + 2*X^3 - 3*X^2 - 2*X + 1)) : ℚ⟦X⟧) ≠ 0 := by
    have h0 : constantCoeff G = 0 := by simpa using congrArg constantCoeff hG
    intro h
    have hc := congrArg constantCoeff h
    norm_num [h0, map_ofNat] at hc
  have dp := congrArg (derivative ℚ) hP
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dp
  have r : X*(X^2 + 1)*(X^2 - X - 1)^2*(X^2 + X - 1)*(X^2 + 3*X - 1)^2 * derivative ℚ G =
      (-2*(X^2 - X - 1)*(X^2 + 3*X - 1)*(3*X^6 + 3*X^5 - 9*X^3 + 6*X^2 + 3*X - 1))*G +
      (-4*X^2*(X^2 + 1)^3) := by
    apply mul_left_cancel₀ nz
    linear_combination (X*(X^2 + 1)*(X^2 - X - 1)^2*(X^2 + X - 1)*(X^2 + 3*X - 1)^2) * dp -
      (2*(X^2 - X - 1)*(X^2 + 3*X - 1)*(5*X^8 + 13*X^7 - 13*X^6 - 20*X^5 - 4*X^3 - X^2 - X + 1)) * hP
  have dr := congrArg (derivative ℚ) r
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dr
  have ode : (-5 * X ^ 2 - 5 * X ^ 3 + 135 * X ^ 4 + 10 * X ^ 5 - 725 * X ^ 6 - 235 * X ^ 7 + 725 * X ^ 8 + 10 * X ^ 9 - 135 * X ^ 10 - 5 * X ^ 11 + 5 * X ^ 12) * derivative ℚ (derivative ℚ G) + (-8 * X + 107 * X ^ 2 + 20 * X ^ 3 - 480 * X ^ 4 - 1584 * X ^ 5 - 705 * X ^ 6 + 2766 * X ^ 7 + 540 * X ^ 8 - 790 * X ^ 9 - 137 * X ^ 10 + 22 * X ^ 11) * derivative ℚ G + (14 + 244 * X - 812 * X ^ 2 - 1776 * X ^ 3 + 2430 * X ^ 4 + 2352 * X ^ 5 - 1248 * X ^ 6 - 756 * X ^ 7 + 42 * X ^ 8) * G =
      -12 * X ^ 2 + 288 * X ^ 3 + 288 * X ^ 5 + 12 * X ^ 6 := by
    have hq : ((X^2 + 1)*(X^2 + X - 1) : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ hq
    linear_combination
      (5*X*(X^2 - 5*X - 1)) * dr +
      (-43*X^2 + 125*X + 7) * r
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  rcases m with _|_|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_X_pow, coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero] <;>
    linear_combination e
