import OMAStatements.S_oeis_a110521

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a110521.main := by
  intro S c G hS _ hc hg n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hG : (24+24*X^2+12*X^3)*G = 30 - 6*X - (6+6*X)*S := by grind
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : d⁄dX ℚ G*(-288+3168*X+3168*X^2+3024*X^3+5040*X^4+1728*X^5) +
      G*(-1440-5760*X+4464*X^2+5760*X^3+2592*X^4) = -1728-6912*X+432*X^2 := by
    linear_combination (-12+132*X+144*X^2)*h2 - (60+216*X)*hG + (6+6*X)^2*(S*h1-2*d⁄dX ℚ S*hS)
  have h := congrArg (coeff (m+4)) key
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
