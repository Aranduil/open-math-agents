import OMAStatements.S_oeis_a359984
-- Problem: A359984: Number of non-crossing antichain covers of {1,...,n} without singletons.
-- Upstream: formal-conjectures statements/oeis-a359984.lean:0 (declaration OMA.S_oeis_a359984.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

open PowerSeries

private theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a359984.main := by
  intro T G hT hG n hn
  have hP : ((X + 1)^3)*G^3 +
      (-3*X^2 - 7*X - 1)*G^2 +
      (4*X - 1)*G +
      (1) = 0 := by
    let R : ℚ⟦X⟧ := 1+X^2*T^2-3*X^3*T^3
    linear_combination
      (-X^3*(9*T^6*X^6 + 18*T^6*X^5 + 9*T^6*X^4 - 6*T^5*X^5 - 3*T^5*X^4 + 3*T^5*X^3 + T^4*X^4 -
        4*T^4*X^3 + 4*T^4*X^2 - 6*T^3*X^3 - 5*T^3*X^2 - 2*T^3*X + 2*T^2*X^2 - T^2*X + T + 1)) * hT +
      ((4*X - 1) + (-3*X^2 - 7*X - 1)*(G+R) + ((X + 1)^3)*((G)^2+G*R+R^2)) * hG
  -- Reduce implicit differentiation modulo the algebraic equation.
  have nz : ((3*(X + 1)^3)*G^2 +
      (-2*(3*X^2 + 7*X + 1))*G +
      (4*X - 1) : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have hc := congrArg (coeff 1) h
    rw [hG] at hc
    norm_num [coeff_one_mul, coeff_one_pow, coeff_X, map_ofNat] at hc
    simp only [← map_ofNat (C : ℚ →+* _), coeff_C] at hc
    norm_num at hc
  have dp := congrArg (derivative ℚ) hP
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dp
  have r : X*(247*X^4 + 480*X^3 + 164*X^2 + 44*X - 4) * derivative ℚ G =
      ((X + 1)^2*(155*X^2 + 36*X - 2))*G^2 +
      (-X*(247*X^3 + 376*X^2 + 238*X - 14))*G +
      (9*X^2 - 46*X + 2) := by
    apply mul_left_cancel₀ nz
    linear_combination (X*(247*X^4 + 480*X^3 + 164*X^2 + 44*X - 4)) * dp -
      (465*G*X^4 + 1038*G*X^3 + 675*G*X^2 + 96*G*X - 6*G + 36*X^3 - 193*X^2 + 54*X - 2) * hP
  have dr := congrArg (derivative ℚ) r
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dr
  have ode : (8 * X ^ 2 - 224 * X ^ 3 + 404 * X ^ 4 + 12400 * X ^ 5 + 53970 * X ^ 6 + 125498 * X ^ 7 + 121577 * X ^ 8 + 38285 * X ^ 9) * derivative ℚ (derivative ℚ G) + (132 * X ^ 2 - 708 * X ^ 3 - 9006 * X ^ 4 + 17618 * X ^ 5 + 122748 * X ^ 6 + 304860 * X ^ 7 + 153140 * X ^ 8) * derivative ℚ G + (144 * X ^ 2 + 444 * X ^ 3 - 24972 * X ^ 4 + 17428 * X ^ 5 + 61706 * X ^ 6 + 76570 * X ^ 7) * G =
      160 * X ^ 2 + 500 * X ^ 3 - 26336 * X ^ 4 := by
    have hq : (247*X^4 + 480*X^3 + 164*X^2 + 44*X - 4 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ hq
    linear_combination
      (X*(X + 1)*(155*X^2 + 36*X - 2)*(247*X^4 + 480*X^3 + 164*X^2 + 44*X - 4)) * dr +
      (2*(24025*G*X^7 + 83235*G*X^6 + 106231*G*X^5 + 59389*G*X^4 + 12760*G*X^3 + 256*G*X^2 - 132*G*X + 4*G -
        38285*X^7 - 167041*X^6 - 239663*X^5 - 104191*X^4 - 21374*X^3 - 500*X^2 + 208*X - 4)) * r +
      (2*(X + 1)^2*(155*X^2 + 36*X - 2)^3) * hP
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  rcases m with _|_|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_X_pow, coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero,
      coeff_zero_eq_constantCoeff_apply] <;>
    linear_combination e
