import OMAStatements.S_oeis_a171849

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a171849.main := by
  intro T G hT hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- Complete the square in the quadratic for T.
  generalize v : 2*X^2*T - (1-X+X^2) = V
  have hV : V^2 = 1-2*X-X^2-2*X^3+X^4 := by
    rw [← v]
    linear_combination -4*X^2*hT
  have h : 2*X*(1-2*X-X^2-2*X^3+X^4)*G = (1-X+X^2)*V+(1-X+X^2)^2-2*X^2 := by
    rw [← v]
    linear_combination 2*X*hG - 2*X^2*hT
  have d := congrArg (d⁄dX ℚ) h
  have e := congrArg (d⁄dX ℚ) hV
  simp [← map_ofNat C] at d e
  simp only [map_ofNat] at d e
  have key : d⁄dX ℚ G*(X-5*X^2+7*X^3-6*X^4+13*X^5-11*X^6+13*X^7-6*X^8+7*X^9-5*X^10+X^11) +
      G*(1-5*X+3*X^2+2*X^3+21*X^4-11*X^5+5*X^6-14*X^7+11*X^8-5*X^9+X^10) = 4*X^3-4*X^5 := by
    apply mul_left_cancel₀ (show (4 : ℚ⟦X⟧) ≠ 0 by rw [← map_ofNat C 4]; simp)
    let A : ℚ⟦X⟧ := 1-X+X^2
    let B : ℚ⟦X⟧ := 1-2*X-X^2-2*X^3+X^4
    linear_combination 2*A*B*d + A^2*(V*e - 2*d⁄dX ℚ V*hV) -
      (A*(-2-2*X-6*X^2+4*X^3)+2*B*(-1+2*X))*h
  have h := congrArg (coeff (m+10)) key
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
