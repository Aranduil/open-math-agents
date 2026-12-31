import OMAStatements.S_oeis_a252354

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a252354.lean (via LTS Wiki)

open OMA.S_oeis_a252354 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a252354.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- Prove the square identity in the substitution algebra, for the whole radicand.
  have hS : S ^ 2 = R := by
    rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
      ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  unfold R at hS
  unfold a
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  -- Eliminate the square root and its derivative before extracting coefficients.
  have key :
      (-4 + 24 * X - 28 * X ^ 2 - 56 * X ^ 3 + 88 * X ^ 4 + 36 * X ^ 5 - 40 * X ^ 6
        + 12 * X ^ 7) * (X * d⁄dX ℚ G) + (12 - 60 * X + 40 * X ^ 2 + 120 * X ^ 3 - 56 * X ^ 4
        - 96 * X ^ 5 + 12 * X ^ 6 + 12 * X ^ 7) * G =
      12 - 52 * X + 12 * X ^ 2 + 108 * X ^ 3 - 12 * X ^ 4 - 60 * X ^ 5 := by
    refine mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) ?_
    linear_combination ((-2 * X ^ 3 + 4 * X ^ 4 + 6 * X ^ 5) * h2 - (-6 * X ^ 2 + 14 * X ^ 3
      + 24 * X ^ 4) * hG + (-X ^ 3) ^ 2 * (S * h1 - 2 * d⁄dX ℚ S * hS))
  have t (i : ℕ) : coeff i (X * d⁄dX ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h := congrArg (coeff (m+7)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/4
