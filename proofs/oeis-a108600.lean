import OMAStatements.S_oeis_a108600

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a108600.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a108600

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a108600.main := by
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
      C 4 * D A * X - C 28 * D A * X ^ 2 + C 32 * D A * X ^ 3 + C 64 * D A * X ^ 4
        - C 4 * D A * X ^ 5 + C 12 * D A * X ^ 6 + C 16 * D A * X ^ 7 - C 4 * A + C 12 * A * X
        + C 56 * A * X ^ 2 - C 160 * A * X ^ 3 - C 12 * A * X ^ 4 + C 36 * A * X ^ 5
        + C 8 * A * X ^ 6 =
      -C 4 + C 12 * X + C 48 * X ^ 2 - C 112 * X ^ 3 - C 60 * X ^ 4 + C 4 * X ^ 5 := by
    refine mul_left_cancel₀ (a := (1 + X : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp)) ?_
    have h := ode S (X + 2 * X ^ 2 + X ^ 3)
      (A * (2 - 8 * X - 2 * X ^ 4) - (2 - 7 * X - 4 * X ^ 2 + X ^ 3))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination h
  have c := congrArg (coeff (k + 6)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination -1 / 4 * c
