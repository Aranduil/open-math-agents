import OMAStatements.S_oeis_a100097

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a100097.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a100097

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a100097.main := by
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
      -C 4 * D A * X - C 4 * D A * X ^ 2 + C 48 * D A * X ^ 3 + C 48 * D A * X ^ 4
        - C 128 * D A * X ^ 5 - C 128 * D A * X ^ 6 + C 8 * A + C 8 * A * X - C 16 * A * X ^ 2
        - C 16 * A * X ^ 3 - C 128 * A * X ^ 4 - C 128 * A * X ^ 5 =
      C 4 * X + C 4 * X ^ 2 := by
    refine mul_left_cancel₀ (a := (-C 1 * X + C 4 * X ^ 3 : ℚ⟦X⟧))
      (ne_of_apply_ne (coeff 1) (by simp [coeff_C_mul, coeff_X_pow])) ?_
    have h := ode S (2 * X ^ 2)
      (A * (1 - 12 * X ^ 2 + 32 * X ^ 4) - (X - 4 * X ^ 3))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat, map_one] at h ⊢
    linear_combination (1 + X) * h
  have c := congrArg (coeff (k + 5)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c
