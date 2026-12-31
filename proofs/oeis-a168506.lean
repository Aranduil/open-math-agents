import OMAStatements.S_oeis_a168506

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a168506.main := by
  intro T W G hT _ hW _ hG _ n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have t := congrArg (d⁄dX ℚ) hT
  have w := congrArg (d⁄dX ℚ) hW
  simp [← map_ofNat C] at t w
  simp only [map_ofNat] at t w
  have r : 2*(1-4*X)*d⁄dX ℚ T + 4*T = 0 := by
    linear_combination T*t - 2*d⁄dX ℚ T*hT
  -- Multiply by the conjugate of W² to express the derivative in the basis 1, T.
  have e : (1-8*X+64*X^3)*d⁄dX ℚ W = (-2+48*X^2+2*(1-2*X)*T)*W := by
    apply mul_left_cancel₀ (show (2-8*X : ℚ⟦X⟧) ≠ 0 from
      fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h)
    linear_combination (1-4*X-4*X*T)*((1-4*X)*(W*w-2*d⁄dX ℚ W*hW) + 2*X*W*r) -
      (-32*(1-4*X)*X^2*d⁄dX ℚ W + 4*X*(4-24*X)*W)*hT
  have d := congrArg (d⁄dX ℚ) e
  simp [← map_ofNat C] at d
  simp only [map_ofNat] at d
  -- Eliminate T and T' to obtain a second-order differential equation for W.
  have v : d⁄dX ℚ (d⁄dX ℚ W)*(1-14*X+56*X^2-384*X^4+512*X^5) +
      d⁄dX ℚ W*(-20*X+160*X^2-320*X^3) + W*(8-88*X+176*X^2+96*X^3) = 0 := by
    apply mul_left_cancel₀ (show (1-8*X+64*X^3 : ℚ⟦X⟧) ≠ 0 from
      fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h)
    let A : ℚ⟦X⟧ := 1-4*X
    let L : ℚ⟦X⟧ := 1-2*X
    let F : ℚ⟦X⟧ := 1-8*X+64*X^3
    linear_combination A*L*F*d + (2*F*(A+L)-A*L*(-2+48*X^2-2*L*T))*e +
      W*(F*L^2*r + 4*A*L^3*hT)
  have f := congrArg (d⁄dX ℚ) v
  simp [← map_ofNat C] at f
  simp only [map_ofNat] at f
  have h : d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ W))*(X-12*X^2+32*X^3+64*X^4-256*X^5) +
      d⁄dX ℚ (d⁄dX ℚ W)*(-4+34*X-64*X^2+32*X^3-256*X^4) +
      d⁄dX ℚ W*(68*X-272*X^2-48*X^3) + W*(-32+200*X+48*X^2) = 0 := by
    apply mul_left_cancel₀ (show (1-2*X : ℚ⟦X⟧) ≠ 0 from fun e => by simpa using congrArg constantCoeff e)
    linear_combination X*f - 4*v
  rw [show W = 1-2*G by linear_combination hG] at h
  simp [← map_ofNat C] at h
  have h := congrArg (coeff (m+3)) h
  rcases m with _|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative] at h ⊢ <;>
  linarith
