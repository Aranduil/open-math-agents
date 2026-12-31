import OMAStatements.S_oeis_a279014

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a279014.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a279014

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a279014.main := by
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
      C 12 * D (D A) * X + C 12 * D (D A) * X ^ 2 - C 684 * D (D A) * X ^ 3
        + C 1668 * D (D A) * X ^ 4 + C 432 * D (D A) * X ^ 5 - C 236 * D A + C 1484 * D A * X
        - C 2540 * D A * X ^ 2 + C 1396 * D A * X ^ 3 + C 1432 * D A * X ^ 4 + C 472 * A
        - C 328 * A * X - C 1624 * A * X ^ 2 + C 392 * A * X ^ 3 =
      -C 636 * X ^ 2 + C 196 * X ^ 3 := by
    refine mul_left_cancel₀ (a := (1 - 12 * X + 49 * X ^ 2 - 72 * X ^ 3 + 16 * X ^ 4 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (1 - 4 * X + X ^ 2)
      (A * (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3) - (1 - 6 * X + 7 * X ^ 2 + 4 * X ^ 3))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (3 * X + 15 * X ^ 2 - 108 * X ^ 3) * h2 + (-59 + 189 * X + 344 * X ^ 2) * h
  have c := congrArg (coeff (k + 4)) q
  rcases k with _ | k <;>
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 4 * c
