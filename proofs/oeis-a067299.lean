import OMAStatements.S_oeis_a067299

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a067299.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a067299

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a067299.main := by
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
      C 204 * D (D A) * X - C 2856 * D (D A) * X ^ 2 - C 6528 * D (D A) * X ^ 3 + C 120 * D A
        - C 2088 * D A * X - C 26688 * D A * X ^ 2 + C 1320 * A - C 8448 * A * X =
      C 3240 := by
    refine mul_left_cancel₀ (a := (1 + 13 * X + 72 * X ^ 2 + 220 * X ^ 3 + 400 * X ^ 4 + 432 * X ^ 5 + 256 * X ^ 6 + 64 * X ^ 7 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (-3 - 15 * X - 24 * X ^ 2 - 12 * X ^ 3)
      (A * (2 + 16 * X + 48 * X ^ 2 + 64 * X ^ 3 + 32 * X ^ 4) - (7 + 33 * X + 48 * X ^ 2 + 20 * X ^ 3))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (-17 * X - 34 * X ^ 2) * h2 + (-10 + 150 * X) * h
  have c := congrArg (coeff (k + 1)) q
  rcases k with _ | _ | k <;>
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 12 * c
