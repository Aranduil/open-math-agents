import OMAStatements.S_oeis_a026571

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026571.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a026571

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a026571.main := by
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
      C 4 * D A * X - C 12 * D A * X ^ 2 - C 12 * D A * X ^ 3 + C 44 * D A * X ^ 4
        + C 8 * D A * X ^ 5 - C 32 * D A * X ^ 6 - C 8 * A + C 24 * A * X + C 24 * A * X ^ 2
        - C 88 * A * X ^ 3 - C 48 * A * X ^ 4 + C 80 * A * X ^ 5 =
      C 16 * X ^ 6 - C 8 * X ^ 7 := by
    refine mul_left_cancel₀ (a := (C 1 * X - C 2 * X ^ 2 - C 3 * X ^ 3 + C 4 * X ^ 4 : ℚ⟦X⟧))
      (ne_of_apply_ne (coeff 1) (by simp [coeff_C_mul, coeff_X_pow])) ?_
    have h := ode S (X ^ 2 - X ^ 3 - 2 * X ^ 4)
      (A * (2 - 4 * X - 6 * X ^ 2 + 8 * X ^ 3) - (-X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 - 4 * X ^ 5))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat, map_one] at h ⊢
    linear_combination h
  have c := congrArg (coeff (k + 11)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
