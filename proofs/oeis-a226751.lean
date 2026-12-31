import OMAStatements.S_oeis_a226751
-- Problem: A226751: G.f.: 1 / (1 + 6*x*G(x) - 7*x*G(x)^2), where G(x) = 1 + x*G(x)^3 is the g.f. of A001764.
-- Upstream: formal-conjectures statements/oeis-a226751.lean:0 (declaration OMA.S_oeis_a226751.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

open PowerSeries

private theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a226751.main := by
  intro T G hT hG n hn
  have hP : ((8*X + 9)*(27*X - 4))*G^3 +
      (-6*(27*X - 4))*G^2 +
      (11)*G +
      (1) = 0 := by
    let L : ℚ⟦X⟧ := 1+6*X*T-7*X*T^2
    have nz : L ≠ 0 := right_ne_zero_of_mul_eq_one hG
    apply mul_left_cancel₀ (pow_ne_zero 3 nz)
    linear_combination
      (X*(343*T^3*X - 882*T^2*X + 756*T*X - 343*T - 216*X - 49)) * hT +
      ((11)*L^2 + (-6*(27*X - 4))*L*(G*L+1) + ((8*X + 9)*(27*X - 4))*((G*L)^2+G*L*1+1^2)) * hG
  -- Reduce implicit differentiation modulo the algebraic equation.
  have nz : ((3*(8*X + 9)*(27*X - 4))*G^2 +
      (-12*(27*X - 4))*G +
      (11) : ℚ⟦X⟧) ≠ 0 := by
    have h0 : constantCoeff G = 1 := by simpa using congrArg constantCoeff hG
    intro h
    have hc := congrArg constantCoeff h
    norm_num [h0, map_ofNat] at hc
  have dp := congrArg (derivative ℚ) hP
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dp
  have r : X*(27*X - 4)*(216*X - 637) * derivative ℚ G =
      (3*(27*X - 4)*(472*X + 91))*G^2 +
      (-3888*X^2 + 2601*X + 910)*G +
      (-2*(243*X - 91)) := by
    apply mul_left_cancel₀ nz
    linear_combination (X*(27*X - 4)*(216*X - 637)) * dp -
      (114696*G*X^2 + 5121*G*X - 3276*G - 5346*X + 2002) * hP
  have dr := congrArg (derivative ℚ) r
  have ddr := congrArg (derivative ℚ) dr
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    map_add, map_sub, map_neg,
    derivative_X, dnum, mul_one, mul_zero, add_zero, zero_add, neg_zero, sub_zero,
    Nat.cast_ofNat, Nat.reduceSub] at dr ddr
  have ode : (1980 * X ^ 3 - 11605 * X ^ 4 - 11880 * X ^ 5) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (2214 * X ^ 2 - 41109 * X ^ 3 - 78624 * X ^ 4) * derivative ℚ (derivative ℚ G) + (-378 * X - 16542 * X ^ 2 - 103872 * X ^ 3) * derivative ℚ G + (582 * X - 17088 * X ^ 2) * G =
      204 * X := by
    have hq : ((27*X - 4)*(216*X - 637)^3 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ hq
    linear_combination
      (-55*X^2*(8*X + 9)*(27*X - 4)*(216*X - 637)^2) * ddr +
      (-2*X*(27*X - 4)*(216*X - 637)*(623040*G*X^2 + 821040*G*X + 135135*G - 2304*X^2 - 509864*X + 82719)) * dr +
      (-6*(1211189760*(derivative ℚ G)*X^5 - 2155222080*(derivative ℚ G)*X^4 -
        4151610760*(derivative ℚ G)*X^3 - 116311195*(derivative ℚ G)*X^2 + 114774660*(derivative ℚ G)*X +
        23820065280*G^2*X^4 + 32453530560*G^2*X^3 + 5887636920*G^2*X^2 - 665900235*G^2*X - 147567420*G^2 -
        462454272*G*X^4 - 20060521344*G*X^3 - 4719908408*G*X^2 + 1768867464*G*X - 93012192*G + 23514624*X^4 +
        983301120*X^3 + 465631704*X^2 + 303602026*X - 11402937)) * r +
      (-54*(472*X + 91)*(992502720*G*X^3 + 235664880*G*X^2 - 19804785*G*X - 5465460*G - 19268928*X^3 -
        317142072*X^2 + 88607974*X - 2533986)) * hP
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  rcases m with _|_|_|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero,
      coeff_zero_eq_constantCoeff_apply] <;>
    linear_combination e
