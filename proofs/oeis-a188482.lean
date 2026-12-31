import OMAStatements.S_oeis_a188482

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a188482.lean (via LTS Wiki)

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a188482.main := by
  intro S G hS _ hG n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have dS := congrArg (d⁄dX ℚ) hS
  have dG := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C] at dS dG
  simp only [map_ofNat] at dS dG
  -- Eliminate the derivative of the root using its quadratic equation.
  have hroot : (1 - 4*X) * d⁄dX ℚ S + 2*S = 0 := by
    refine mul_left_cancel₀ (a := (2 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    linear_combination S * dS - 2 * d⁄dX ℚ S * hS
  have h : d⁄dX ℚ G * (-X + 7*X^2 - 8*X^3 - 15*X^4 - 4*X^5) +
      G * (1 - 2*X - 2*X^2 - 22*X^3 - 10*X^4) = 1 - 2*X + X^2 := by
    refine mul_left_cancel₀ (a := (2 * (1 - 4 * X) : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    linear_combination -X * (1-4 * X) * dG + (1-6 * X) * hG - X ^ 2 * hroot
  have h := congrArg (coeff (m+4)) h
  rcases m with _ | m <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X,
      coeff_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
    linarith
