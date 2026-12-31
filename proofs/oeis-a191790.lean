import OMAStatements.S_oeis_a191790

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a191790.lean (via LTS Wiki)

open OMA.S_oeis_a191790 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a191790.main := by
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
      (4 * X - 4 * X ^ 2 - 20 * X ^ 3 + 20 * X ^ 4 + 16 * X ^ 5 - 16 * X ^ 6) * d⁄dX ℚ G
        + (-4 * X - 4 * X ^ 3 + 24 * X ^ 4 - 16 * X ^ 5) * G =
      12 * X ^ 3 := by
    refine mul_left_cancel₀ (a := (1 - 2 * X : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    linear_combination X * ((2 - 2 * X - 8 * X ^ 2 + 8 * X ^ 3) * h2 - (-2 - 8 * X
      + 16 * X ^ 2) * hG + (1 - X) ^ 2 * (S * h1 - 2 * d⁄dX ℚ S * hS))
  have h := congrArg (coeff (m+6)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul,
    coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4
