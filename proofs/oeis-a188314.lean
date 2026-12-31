import OMAStatements.S_oeis_a188314

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a188314.main := by
  intro T G hT _ hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- Squaring removes T because (1-X²)² = (1+X)(1-X)(1-X²).
  have w : (1-X^2-2*X*G)^2 = (1+X)*(1-5*X-X^2+X^3) := by
    rw [hG]
    linear_combination (1+X)*hT
  have t := congrArg (derivative ℚ) w
  simp [← map_ofNat C] at t
  simp only [map_ofNat] at t
  have E : 2*(-2*(X*((1-5*X-X^2+X^3)*((1+X)*((1+5*X)*derivative ℚ G))))
      - 2*((1+5*X)*((1-2*X-X^4)*G)) + (1+5*X)*((1+X)*(2+2*X+4*X^2))) = 0 :=
    by linear_combination (1+5*X)*((1-X^2-2*X*G)*t + 4*(X+G+X*derivative ℚ G)*w)
  simp only [← map_ofNat (C (R := ℚ))] at E
  have c := congrArg (coeff (m+5)) E
  rcases m with _ | m <;>
  simp [mul_add, mul_sub, add_mul, sub_mul, mul_assoc, pow_succ, coeff_derivative, coeff_X] at c ⊢ <;>
  linear_combination (-1/4 : ℚ) * c
