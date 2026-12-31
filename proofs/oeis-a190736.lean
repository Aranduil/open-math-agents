import OMAStatements.S_oeis_a190736

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a190736.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a190736

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a190736.main := by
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
      C 44 * D (D A) * X - C 396 * D (D A) * X ^ 2 + C 616 * D (D A) * X ^ 3
        - C 836 * D (D A) * X ^ 4 + C 176 * D (D A) * X ^ 6 - C 96 * D A + C 600 * D A * X
        + C 64 * D A * X ^ 2 - C 1608 * D A * X ^ 3 - C 528 * D A * X ^ 4 + C 848 * D A * X ^ 5
        - C 240 * A - C 400 * A * X + C 408 * A * X ^ 2 - C 672 * A * X ^ 3 + C 496 * A * X ^ 4 =
      -C 432 - C 408 * X + C 216 * X ^ 2 := by
    refine mul_left_cancel₀ (a := (2 + X : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (-2 - X)
      (A * (2 - 2 * X + 4 * X ^ 2 + 2 * X ^ 3) - (4 - 5 * X - 2 * X ^ 2))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (-11 * X) * h2 + (24) * h
  have c := congrArg (coeff (k + 4)) q
  rcases k with _ | _ | k <;>
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 4 * c
