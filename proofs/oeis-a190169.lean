import OMAStatements.S_oeis_a190169

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a190169.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a190169

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a190169.main := by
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
      -C 4 * D (D A) * X - C 4 * D (D A) * X ^ 2 + C 56 * D (D A) * X ^ 3
        - C 68 * D (D A) * X ^ 4 + C 72 * D (D A) * X ^ 5 - C 68 * D (D A) * X ^ 6
        + C 76 * D (D A) * X ^ 7 - C 64 * D (D A) * X ^ 8 + C 16 * D (D A) * X ^ 9 + C 4 * D A
        + C 72 * D A * X - C 208 * D A * X ^ 2 + C 184 * D A * X ^ 3 - C 8 * D A * X ^ 4
        + C 220 * D A * X ^ 6 - C 280 * D A * X ^ 7 + C 88 * D A * X ^ 8 + C 64 * A * X ^ 3 =
      -C 32 * X ^ 3 := by
    refine mul_left_cancel₀ (a := (1 - 6 * X + 11 * X ^ 2 - 10 * X ^ 3 + 22 * X ^ 4 - 30 * X ^ 5 + 15 * X ^ 6 - 30 * X ^ 7
        + 22 * X ^ 8 - 10 * X ^ 9 + 11 * X ^ 10 - 6 * X ^ 11 + X ^ 12 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + X ^ 4)
      (A * (2 - 6 * X + 4 * X ^ 2 - 6 * X ^ 3 + 4 * X ^ 4 - 6 * X ^ 5 + 2 * X ^ 6) - (-1 + 3 * X - 2 * X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5 - X ^ 6))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (-X - 2 * X ^ 2 + 13 * X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5 - 12 * X ^ 6
      + 4 * X ^ 7) * h2 + (1 + 12 * X - 61 * X ^ 2 + 12 * X ^ 3 - 25 * X ^ 4 + 92 * X ^ 5
      - 34 * X ^ 6) * h
  have c := congrArg (coeff (k + 8)) q
  rcases k with _ | k <;>
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 4 * c
