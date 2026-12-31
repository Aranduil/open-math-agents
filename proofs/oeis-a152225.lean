import OMAStatements.S_oeis_a152225

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a152225.lean (via LTS Wiki)
open OMA.S_oeis_a152225 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a152225.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- Apply the binomial identity before expanding the radicand.
  have hS : S ^ 2 = R := by
    rw [sq, S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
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
  -- The polynomial differential equation encodes the recurrence.
  have key :
      (4 - 16 * X + 16 * X ^ 2 - 16 * X ^ 3) * d⁄dX ℚ G + (8 - 16 * X + 24 * X ^ 2) * G =
      8 * X - 12 * X ^ 2 + 8 * X ^ 3 - 8 * X ^ 4 := by
    linear_combination (2 - 8*X + 8*X^2 - 8*X^3)*h2 + (4 - 8*X + 12*X^2)*hG -
      S*h1 + 2*d⁄dX ℚ S*hS
  have h := congrArg (coeff (m+5)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul,
    coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4
