import OMAStatements.S_oeis_a270661

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a270661.lean (via LTS Wiki)

open OMA.S_oeis_a270661 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a270661.main := by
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
      (4 * X - 16 * X ^ 2 - 52 * X ^ 3 + 64 * X ^ 4 + 76 * X ^ 5 - 64 * X ^ 6 - 28 * X ^ 7
        + 16 * X ^ 8) * d⁄dX ℚ G + (80 * X ^ 2 - 8 * X ^ 3 - 48 * X ^ 4 - 16 * X ^ 5
        - 8 * X ^ 7) * G =
      4 * X + 24 * X ^ 2 + 36 * X ^ 3 - 16 * X ^ 4 - 36 * X ^ 5 + 24 * X ^ 6 - 4 * X ^ 7 := by
    refine mul_left_cancel₀ (a := (1 - X : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp)) ?_
    linear_combination -X * ((-2 + 8 * X + 24 * X ^ 2 - 24 * X ^ 3 - 14 * X ^ 4
      + 8 * X ^ 5) * h2 - (2 + 38 * X - 50 * X ^ 2 - 34 * X ^ 3 + 28 * X ^ 4) * hG + (-1
      - 2 * X + X ^ 2) ^ 2 * (S * h1 - 2 * d⁄dX ℚ S * hS))
  have h := congrArg (coeff (m+8)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul,
    coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4
