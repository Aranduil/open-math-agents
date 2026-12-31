import OMAStatements.S_oeis_a154623

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a154623.main := by
  intro T G hT _ hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have w : (3-2*G)^2*(1-5*X) = 1-9*X := by
    rw [hG]
    linear_combination hT
  have d := congrArg (d⁄dX ℚ) w
  simp [← map_ofNat C] at d
  simp only [map_ofNat] at d
  have e : d⁄dX ℚ G*(4-56*X+180*X^2) + G*8 = 12 := by
    linear_combination -(1-5*X)*((3-2*G)*d + 4*d⁄dX ℚ G*w) - 5*(3-2*G)*w
  have h := congrArg (coeff (m+1)) e
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
