import OMAStatements.S_oeis_a220899

open PowerSeries

private theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a220899.main := by
  intro Y T U G hY hT hU hG n hn
  have y0 : constantCoeff Y = 0 := by simpa using congrArg constantCoeff hY
  have hs := HasSubst.of_constantCoeff_zero' y0
  let V := substAlgHom hs T
  have hv : (1+X)*V = 1+X+X*V^3 := by
    have a := congrArg (substAlgHom hs) hT
    rw [map_add, map_one, map_mul, map_pow, substAlgHom_X] at a
    dsimp [V]
    linear_combination (1+X)*a + (substAlgHom hs T)^3*hY
  have h : G = (1-X)*V*(3-V) := by
    rw [hG, hU, ← coe_substAlgHom hs, map_mul, map_sub, map_ofNat, mul_assoc]
  have hP : (X^2)*G^3 +
      (-2*X*(X - 1)*(X + 1))*G^2 +
      (-(X - 1)^2*(X + 1)*(17*X - 1))*G +
      (-(X - 1)^3*(X + 1)*(25*X - 2)) = 0 := by
    let Z := (1-X)*V*(3-V)
    linear_combination
      (-(X - 1)^3*(V^3*X - 9*V^2*X + 26*V*X - V - 25*X + 2)) * hv +
      (X*(X*(G*(G + Z) + X*(-17*X + 2*(-G - Z + 9)) + Z^2 + 16) + 2*(G + Z - 9)) + 1) * h
  -- Reduce the first derivative modulo the cubic.
  have nz : ((3*X^2)*G^2 +
      (-4*X*(X - 1)*(X + 1))*G +
      (-(X - 1)^2*(X + 1)*(17*X - 1)) : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    simp at hc
  have dp := congrArg (derivative ℚ) hP
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dp
  have r : X*(X - 1)*(X + 1)*(23*X - 4) * derivative ℚ G =
      (-2*X)*G^2 +
      (23*X^3 + 16*X^2 + 5*X - 6)*G +
      (12*(X - 1)^2*(X + 1)) := by
    apply mul_left_cancel₀ nz
    linear_combination (X*(X - 1)*(X + 1)*(23*X - 4)) * dp -
      (-6*G*X + 115*X^3 + 36*X^2 - 31*X - 6) * hP
  have dr := congrArg (derivative ℚ) r
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dr
  have ode : (-23*X^7 + 4*X^6 + 46*X^5 - 8*X^4 - 23*X^3 + 4*X^2) * derivative ℚ (derivative ℚ G) +
      (48*X^5 + 38*X^4 - 58*X^3 - 38*X^2 + 10*X) * derivative ℚ G +
      (-48*X^4 - 90*X^3 - 18*X^2 + 2*X + 2) * G =
      -4*X^4 + 8*X^3 - 8*X + 4 := by
    have hq : (23*X - 4 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ hq
    linear_combination
      (-X*(X - 1)*(X + 1)*(23*X - 4)) * dr +
      (X*(4*G + 69*X^2 + 20*X - 13)) * r +
      (-8) * hP
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
    coeff_X_pow_mul', coeff_X_pow, coeff_derivative] at e
  simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat]
  linear_combination e
