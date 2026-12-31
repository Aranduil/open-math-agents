import OMAStatements.S_oeis_a212205

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a212205.main := by
  intro S G hS _ hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : d⁄dX ℚ G*(4*X+8*X^2-48*X^3-96*X^4+148*X^5+296*X^6-24*X^7-48*X^8) +
      G*(4-72*X^2-48*X^3+284*X^4+272*X^5-24*X^6) = 4+8*X-40*X^2-72*X^3+60*X^4+48*X^5-24*X^6 := by
    linear_combination 2*(1+2*X)*(1-6*X^2+X^4)*h2 - (4-12*X-48*X^2+4*X^3+12*X^4)*hG +
      (1+2*X)^2*(S*h1-2*d⁄dX ℚ S*hS)
  have h := congrArg (coeff (m+7)) key
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
