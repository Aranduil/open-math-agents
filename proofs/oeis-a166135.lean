import OMAStatements.S_oeis_a166135

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a166135.main := by
  intro T U G hT _ hU _ hG _ n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have t := congrArg (d⁄dX ℚ) hT
  have u := congrArg (d⁄dX ℚ) hU
  simp [← map_ofNat C] at t u
  simp only [map_ofNat] at t u
  -- Rationalize the logarithmic derivative of U using the conjugate of X U².
  have e : X*(1-4*X)*(4+9*X)*d⁄dX ℚ U = ((1+6*X)*T-(1-4*X))*U := by
    apply mul_left_cancel₀ (mul_ne_zero (show (2 : ℚ⟦X⟧) ≠ 0 by rw [← map_ofNat C 2]; simp) X_ne_zero)
    linear_combination T*(2-3*X+2*T)*(T*(U*(X*u-hU)-2*X*d⁄dX ℚ U*hU)-X*U*t+2*U*hT) -
      ((2*X^2*(4+9*X)-8*X*T^2)*d⁄dX ℚ U + (2*X+4*T)*U)*hT
  have d := congrArg (d⁄dX ℚ) e
  simp [← map_ofNat C] at d
  simp only [map_ofNat] at d
  have h : d⁄dX ℚ (d⁄dX ℚ U)*(4*X+17*X^2-78*X^3-216*X^4) +
      d⁄dX ℚ U*(6-2*X-132*X^2-324*X^3) - U*(12+12*X) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero X_ne_zero (show (2*(1-4*X)*(4+9*X) : ℚ⟦X⟧) ≠ 0 from
      fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h))
    let D : ℚ⟦X⟧ := 1+6*X
    linear_combination 2*D*X*(1-4*X)*(4+9*X)*d +
      2*(1-14*X+84*X^2+324*X^3+D^2*T)*e +
      U*D^2*(X*(4+9*X)*(T*t - 2*d⁄dX ℚ T*hT) + 2*D*hT)
  rw [show U = 1+2*G by linear_combination -hG] at h
  simp [← map_ofNat C] at h
  have h := congrArg (coeff (m+2)) h
  rcases m with _|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative] at h ⊢ <;>
  linarith
