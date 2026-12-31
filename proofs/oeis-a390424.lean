import OMAStatements.S_oeis_a390424
-- Problem: A390424: Expansion of 1/(2 - g^2)^2, where g = 1+x*g^3 is the g.f. of A001764.
-- Upstream: formal-conjectures statements/oeis-a390424.lean:0 (declaration OMA.S_oeis_a390424.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

open PowerSeries

private theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a390424.main := by
  intro T G hT hG h0 n hn
  have hP : ((8*X^2 - 8*X + 1)^2)*G^3 +
      (-48*X^4 + 64*X^3 - 44*X^2 + 12*X - 1)*G^2 +
      (2*X^2*(6*X^2 - 4*X + 1))*G +
      (-X^4) = 0 := by
    let L : ℚ⟦X⟧ := (2-T^2)^2
    have nz : L ≠ 0 := right_ne_zero_of_mul_eq_one hG
    apply mul_left_cancel₀ (pow_ne_zero 3 nz)
    linear_combination
      ((T^3*X - T - 1)*(T^6*X^2 - 12*T^4*X^2 + 2*T^4*X + 48*T^2*X^2 - 16*T^2*X + T^2 - 64*X^2 + 32*X -
        3)) * hT +
      ((2*X^2*(6*X^2 - 4*X + 1))*L^2 + (-48*X^4 + 64*X^3 - 44*X^2 + 12*X - 1)*L*(G*L+1) + ((8*X^2 -
        8*X + 1)^2)*((G*L)^2+G*L*1+1^2)) * hG
  -- Reduce implicit differentiation modulo the algebraic equation.
  have nz : ((3*(8*X^2 - 8*X + 1)^2)*G^2 +
      (-2*(48*X^4 - 64*X^3 + 44*X^2 - 12*X + 1))*G +
      (2*X^2*(6*X^2 - 4*X + 1)) : ℚ⟦X⟧) ≠ 0 := by
    rw [coeff_zero_eq_constantCoeff_apply] at h0
    intro h
    have hc := congrArg constantCoeff h
    norm_num [h0, map_ofNat] at hc
  have dp := congrArg (derivative ℚ) hP
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dp
  have r : X*(27*X - 4)*(64*X^3 - 64*X^2 + 21*X - 2) * derivative ℚ G =
      (-4*(8*X^2 - 8*X + 1)*(124*X^2 - 54*X + 5))*G^2 +
      (4*(208*X^4 - 472*X^3 + 285*X^2 - 66*X + 5))*G +
      (4*X^2*(10*X^2 + 5*X - 1)) := by
    apply mul_left_cancel₀ nz
    linear_combination (X*(27*X - 4)*(64*X^3 - 64*X^2 + 21*X - 2)) * dp -
      (-4*(2976*G*X^4 - 4272*G*X^3 + 1788*G*X^2 - 282*G*X + 15*G - 1608*X^4 + 1964*X^3 - 855*X^2 +
      156*X - 10)) * hP
  have dr := congrArg (derivative ℚ) r
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dr
  have ode : (20 * X ^ 2 - 511 * X ^ 3 + 4922 * X ^ 4 - 21788 * X ^ 5 + 42416 * X ^ 6 - 26784 * X ^ 7) * derivative ℚ (derivative ℚ G) + (-30 * X + 435 * X ^ 2 - 908 * X ^ 3 - 11084 * X ^ 4 + 56576 * X ^ 5 - 80352 * X ^ 6) * derivative ℚ G + (120 * X - 1720 * X ^ 2 + 6272 * X ^ 3 - 704 * X ^ 4 - 23808 * X ^ 5) * G =
      -20 * X ^ 2 + 208 * X ^ 3 + 320 * X ^ 4 - 5952 * X ^ 5 := by
    have hq : ((27*X - 4)*(64*X^3 - 64*X^2 + 21*X - 2)^2 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ hq
    linear_combination
      (-X*(27*X - 4)*(8*X^2 - 8*X + 1)*(124*X^2 - 54*X + 5)*(64*X^3 - 64*X^2 + 21*X - 2)) * dr +
      (2*(3936256*G*X^8 - 11300864*G*X^7 + 12840960*G*X^6 - 7535616*G*X^5 + 2531392*G*X^4 - 505152*G*X^3 +
        59184*G*X^2 - 3760*G*X + 100*G + 1301504*X^8 - 4177408*X^7 + 4283328*X^6 - 2121448*X^5 + 572428*X^4 -
        85945*X^3 + 6746*X^2 - 216*X)) * r +
      (-32*(8*X^2 - 8*X + 1)*(124*X^2 - 54*X + 5)^3) * hP
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  rcases m with _|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_X_pow, coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero] <;>
    linear_combination e
