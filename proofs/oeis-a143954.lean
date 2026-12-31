import OMAStatements.S_oeis_a143954

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a143954.lean (via LTS Wiki)
open OMA.S_oeis_a143954 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a143954.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- Apply the binomial identity before expanding the radicand.
  have hS : S ^ 2 = R := by
    rw [sq, S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
      ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  unfold a
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [R, ← map_ofNat C] at h1 h2 hS
  simp only [map_ofNat] at h1 h2 hS
  -- The polynomial differential equation encodes the recurrence.
  have key :
      (-1+6 * X-9 * X ^ 2+4 * X ^ 3) * (X * d⁄dX ℚ G) + (1-2 * X-5 * X ^ 2+6 * X ^ 3) * G =
      -X ^ 2 := by
    apply mul_left_cancel₀ (a := 4 - 16 * X) (ne_of_apply_ne constantCoeff (by simp [map_ofNat]))
    linear_combination (2-12*X)*hG-(2*X-8*X^2)*h2-X^2*(S*h1-2*d⁄dX ℚ S*hS)
  have t (i : ℕ) : coeff i (X * d⁄dX ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h := congrArg (coeff (m+3)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h
