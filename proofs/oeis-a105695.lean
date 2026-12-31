import OMAStatements.S_oeis_a105695

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a105695.main := by
  intro S G hS _ hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have w : (1-X^2-2*X*G)^2 = (1-X)^2*(1+X)*(1-3*X) := by
    rw [hG]
    linear_combination (1-X)^2*(1+X)*hS
  have t := congrArg (d⁄dX ℚ) w
  simp [← map_ofNat C] at t
  simp only [map_ofNat] at t
  have key : d⁄dX ℚ G*(-4*X+12*X^2+4*X^3-12*X^4) +
      G*(-4+4*X+4*X^2+12*X^3) = -4+4*X+4*X^2-4*X^3 := by
    apply mul_left_cancel₀ (show (1-X : ℚ⟦X⟧) ≠ 0 from fun e => by simpa using congrArg constantCoeff e)
    linear_combination (1-X^2-2*X*G)*t + 4*(X+G+X*d⁄dX ℚ G)*w
  have h := congrArg (coeff (m+4)) key
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
