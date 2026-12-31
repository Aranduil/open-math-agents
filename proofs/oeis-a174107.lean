import OMAStatements.S_oeis_a174107

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a174107.main := by
  intro S G hS _ hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have w : (1-X+X^2)*(1-2*X*G)^2 = 1-5*X+X^2 := by
    rw [hG]
    linear_combination hS
  have t := congrArg (d⁄dX ℚ) w
  simp [← map_ofNat C] at t
  simp only [map_ofNat] at t
  have key : d⁄dX ℚ G*(-4*X+24*X^2-28*X^3+24*X^4-4*X^5) +
      G*(-4+16*X-28*X^2+32*X^3-4*X^4) = -4+4*X^2 := by
    linear_combination (1-X+X^2)*((1-2*X*G)*t + 4*(G+X*d⁄dX ℚ G)*w) - (2*X-1)*(1-2*X*G)*w
  have h := congrArg (coeff (m+4)) key
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
