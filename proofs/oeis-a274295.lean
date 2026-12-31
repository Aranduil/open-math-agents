import OMAStatements.S_oeis_a274295

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a274295.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a274295

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a274295.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  -- The coefficient of this differential equation gives the recurrence.
  have q :
      -C 2 * D A * X + C 14 * D A * X ^ 2 - C 28 * D A * X ^ 3 + C 12 * D A * X ^ 4
        + C 22 * D A * X ^ 5 - C 26 * D A * X ^ 6 + C 8 * D A * X ^ 7 + C 4 * A - C 22 * A * X
        + C 28 * A * X ^ 2 + C 28 * A * X ^ 3 - C 92 * A * X ^ 4 + C 74 * A * X ^ 5
        - C 20 * A * X ^ 6 =
      C 4 - C 20 * X + C 20 * X ^ 2 + C 34 * X ^ 3 - C 80 * X ^ 4 + C 110 * X ^ 5
        + C 28 * X ^ 6 + C 48 * X ^ 7 := by
    refine mul_left_cancel₀ (a := (-C 1 * X + C 6 * X ^ 2 - C 9 * X ^ 3 + C 4 * X ^ 4 : ℚ⟦X⟧))
      (ne_of_apply_ne (coeff 1) (by simp [coeff_C_mul, coeff_X_pow])) ?_
    have h := ode S (X ^ 2 - 2 * X ^ 3 + 2 * X ^ 5 - X ^ 6)
      (A * (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 4 * X ^ 4) - (1 - 6 * X + 10 * X ^ 2 - 9 * X ^ 3 + 8 * X ^ 4 - 16 * X ^ 5))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat, map_one] at h ⊢
    linear_combination h
  have c := congrArg (coeff (k + 8)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 2 * c
