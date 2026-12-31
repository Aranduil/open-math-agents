import OMAStatements.S_oeis_a162477

-- Eliminate T before differentiating the squared series.
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a162477.main := by
  intro T G hT _ hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have w : ((1-X)^2 - 2*X*G)^2 = (1-X)^4-4*X := by
    rw [hG]
    linear_combination hT
  have t := congrArg (derivative ℚ) w
  simp [← map_ofNat C] at t
  simp only [map_ofNat] at t
  have s (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have E : ((1-X)^4-4*X) * (-4*(1-X+G+X*derivative ℚ G))
      + (4*(1+(1-X)^3)) * ((1-X)^2 - 2*X*G) = 0 := by
    linear_combination ((1-X)^2 - 2*X*G)*t + 4*(1-X+G+X*derivative ℚ G)*w
  have c := congrArg (coeff (m+4)) E
  rcases m with _ | m <;>
    simp [← map_ofNat C, mul_add, mul_sub, add_mul, sub_mul, mul_assoc, pow_succ, s, coeff_X, coeff_C] at c ⊢ <;>
    linear_combination c / -4
