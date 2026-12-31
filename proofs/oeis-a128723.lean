import OMAStatements.S_oeis_a128723

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a128723.lean (via LTS Wiki)

open OMA.S_oeis_a128723 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a128723.main := by
  have hS : S * S = R := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
      ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
      binomialSeries_nat]
    simp [substAlgHom_X]
  set A := (1 - X^2 - S) * (3+X)⁻¹ with hA
  have hB : (1 - X^2 - A*(3+X))^2 = R := by
    rw [hA, mul_assoc, PowerSeries.inv_mul_cancel, ← hS]; ring; simp [map_ofNat]
  -- Differentiate the square and eliminate the root without dividing by it.
  have hO :
      (C 6 - C 34 * X + C 18 * X^2 + C 10 * X^3) * d⁄dX ℚ A + (C 20 - C 36 * X) * A =
      C 6 - C 14 * X + C 18 * X^2 - C 10 * X^3 := by
    linear_combination (norm := (simp [R, ← map_ofNat C]; simp only [map_ofNat]; ring1))
      2 * d⁄dX ℚ (1 - X^2 - A*(3+X)) * hB - (1 - X^2 - A*(3+X)) * congrArg (d⁄dX ℚ) hB
  intro n hn
  obtain ⟨n, rfl⟩ := le_iff_exists_add'.1 hn
  have := congrArg (coeff (n+4)) hO
  simp [a, ← hA, add_mul, sub_mul, mul_assoc, coeff_X_pow_mul', coeff_derivative] at this ⊢
  linarith
