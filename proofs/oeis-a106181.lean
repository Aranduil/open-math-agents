import OMAStatements.S_oeis_a106181

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a106181.main := by
  intro S c G hSq _ hc hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have w : 4*X^2*G = (2+2*X)*S-2-2*X-4*X^2 := by grind
  have t := congrArg (d⁄dX ℚ) w
  have e := congrArg (d⁄dX ℚ) hSq
  simp [← map_ofNat C] at e t
  simp only [map_ofNat] at e t
  have key : d⁄dX ℚ G*(8*X+8*X^2+32*X^3+32*X^4) + G*(16+8*X+32*X^2) = 24*X-16*X^2 := by
    apply mul_left_cancel₀ X_ne_zero
    linear_combination 2*(1+X)*(1+4*X^2)*t - 2*(1+4*X+8*X^2)*w + 2*(1+X)^2*(S*e-2*d⁄dX ℚ S*hSq)
  have h := congrArg (coeff (m+3)) key
  rcases m with _|m <;>
  simp [pow_succ, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
