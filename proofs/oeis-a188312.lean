import OMAStatements.S_oeis_a188312

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a188312.main := by
  intro T G hT _ hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have w : (1+X)*(1-X-2*X*G)^2 = 1-5*X-X^2+X^3 := by
    rw [hG]
    linear_combination hT
  have t := congrArg (d⁄dX ℚ) w
  simp [← map_ofNat C] at t
  simp only [map_ofNat] at t
  have h : d⁄dX ℚ G*(-4*X+16*X^2+24*X^3-4*X^5) +
      G*(-4+4*X+20*X^2+4*X^3) = -4-4*X-8*X^2 := by
    linear_combination (1+X)*((1-X-2*X*G)*t + 2*(1+2*G+2*X*d⁄dX ℚ G)*w) - (1-X-2*X*G)*w
  have h := congrArg (coeff (m+4)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
