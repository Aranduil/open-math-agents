import OMAStatements.S_oeis_a151483
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a151483.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e1 := congr(d⁄dX ℚ $h1)
  have e2 := congr(d⁄dX ℚ $h2)
  simp [← map_ofNat C] at e1 e2
  simp only [map_ofNat] at e1 e2
  have h : d⁄dX ℚ G * (X - 4*X^2 - 12*X^3) + G * (3 - 4*X - 12*X^2) = 3 := by
    apply mul_left_cancel₀ (a := (64 * X^2 : ℚ⟦X⟧))
    · exact mul_ne_zero (by simp [← map_ofNat C]) (pow_ne_zero _ X_ne_zero)
    · linear_combination 2*(1-4*X-12*X^2)*e2 + 2*(8+24*X)*h2 +
        (1-6*X)*(S*e1 - 2*d⁄dX ℚ S*h1)
  have h := congrArg (coeff (m+2)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith

