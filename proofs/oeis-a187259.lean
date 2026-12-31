import OMAStatements.S_oeis_a187259
-- Problem: A187259: Number of UH^jU's, DH^jD's, and DH^jU's for some j>0, in all peakless Motzkin paths of length n (here U=(1,1), D=(1,-1) and H=(1,0); can be easily expressed using RNA secondary structure terminology).
-- Upstream: formal-conjectures statements/oeis-a187259.lean:0 (declaration OMA.S_oeis_a187259.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

open PowerSeries

private theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a187259.main := by
  intro T G hT hG n hn
  have hP : (X*(X - 1)^2*(X^2 - 3*X + 1)*(X^2 + X + 1))*G^2 +
      ((X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)*(2*X^3 - 2*X^2 + 6*X - 3))*G +
      (X^6*(2*X^2 - 3*X - 6)) = 0 := by
    let L : ℚ⟦X⟧ := (1-X)*(1-X^2*T^2)
    have nz : L ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      simp [L] at hc
    apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    let R : ℚ⟦X⟧ := X^5*T^2*(3*T-1)*(T-1)
    linear_combination
      (-X^5*(X - 1)^2*(9*T^6*X^8 - 18*T^6*X^7 - 9*T^6*X^6 - 18*T^6*X^5 + 9*T^6*X^4 - 15*T^5*X^8 +
        21*T^5*X^7 + 42*T^5*X^6 + 21*T^5*X^5 - 6*T^5*X^4 - 27*T^5*X^3 + 9*T^5*X^2 + 7*T^4*X^8 -
        2*T^4*X^7 - 43*T^4*X^6 - 2*T^4*X^5 - 5*T^4*X^4 + 36*T^4*X^3 - 12*T^4*X^2 - T^3*X^8 - T^3*X^7 +
        13*T^3*X^6 + 2*T^3*X^5 - 28*T^3*X^4 - 6*T^3*X^3 - 3*T^3*X^2 + 27*T^3*X - 9*T^3 - T^2*X^6 -
        8*T^2*X^5 + 25*T^2*X^4 + 2*T^2*X^3 + 20*T^2*X^2 - 18*T^2*X + 3*T^2 + 2*T*X^5 - 5*T*X^4 - T*X^3 +
        3*T*X^2 - 6*T*X + 2*X^3 - 3*X^2 - 6*X)) * hT +
      (((X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)*(2*X^3 - 2*X^2 + 6*X - 3))*L + (X*(X - 1)^2*(X^2 -
        3*X + 1)*(X^2 + X + 1))*(G*L+R)) * hG
  -- Reduce implicit differentiation modulo the algebraic equation.
  have nz : ((2*X*(X - 1)^2*(X^2 - 3*X + 1)*(X^2 + X + 1))*G +
      ((X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)*(2*X^3 - 2*X^2 + 6*X - 3)) : ℚ⟦X⟧) ≠ 0 := by
    have h0 : constantCoeff G = 0 := by simpa using congrArg constantCoeff hG
    intro h
    have hc := congrArg constantCoeff h
    norm_num [h0, map_ofNat] at hc
  have dp := congrArg (derivative ℚ) hP
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dp
  have r : X*(X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)*(2*X^5 - 6*X^4 + 4*X^3 - 5*X^2 + 9*X - 3) * derivative ℚ G =
      (2*X^10 - 10*X^9 + 14*X^8 - 2*X^7 - 17*X^6 + 25*X^5 - 10*X^4 + 11*X^3 - 22*X^2 + 15*X - 3)*G +
      (2*X^6*(X^4 + X^3 - 17*X^2 + 9*X + 21)) := by
    apply mul_left_cancel₀ nz
    linear_combination (X*(X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)*(2*X^5 - 6*X^4 + 4*X^3 - 5*X^2 + 9*X - 3)) * dp -
      ((X - 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)*(18*X^5 - 42*X^4 + 20*X^3 - 15*X^2 + 9*X + 3)) * hP
  have dr := congrArg (derivative ℚ) r
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dr
  have ode : (-42968 * X ^ 2 - 33354 * X ^ 3 + 587317 * X ^ 4 - 549823 * X ^ 5 + 176865 * X ^ 6 - 587317 * X ^ 7 + 592791 * X ^ 8 - 143511 * X ^ 9) * derivative ℚ (derivative ℚ G) + (102055 * X + 788000 * X ^ 2 - 2659668 * X ^ 3 + 1872053 * X ^ 4 - 929642 * X ^ 5 - 14116 * X ^ 6 + 855950 * X ^ 7 - 384922 * X ^ 8) * derivative ℚ G + (187991 + 1042699 * X - 2694921 * X ^ 2 + 1193176 * X ^ 3 + 913280 * X ^ 4 - 456912 * X ^ 5 - 471028 * X ^ 6 + 384922 * X ^ 7) * G =
      -977438 * X ^ 6 - 384922 * X ^ 7 := by
    have hq : (2*X^5 - 6*X^4 + 4*X^3 - 5*X^2 + 9*X - 3 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ hq
    linear_combination
      (-X*(143511*X^2 - 162258*X - 42968)) * dr +
      (1050188*X^2 - 1203841*X - 187991) * r
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  rcases m with _|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_X_pow, coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero] <;>
    linear_combination e
