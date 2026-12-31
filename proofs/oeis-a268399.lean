import OMAStatements.S_oeis_a268399

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a268399.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a268399

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a268399.main := by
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
      -C 2564 * D (D A) * X - C 2564 * D (D A) * X ^ 2 - C 16268 * D (D A) * X ^ 3
        + C 270192 * D (D A) * X ^ 4 + C 23732 * D A - C 4160 * D A * X + C 25740 * D A * X ^ 2
        - C 1235544 * D A * X ^ 3 + C 94928 * A + C 320736 * A * X + C 1304424 * A * X ^ 2 =
      C 818104 * X ^ 6 + C 2652720 * X ^ 7 := by
    refine mul_left_cancel₀ (a := (-1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (-1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4)
      (A * (2) - (1 - 4 * X + X ^ 2 - X ^ 4 + 10 * X ^ 5))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (-641 * X - 3205 * X ^ 2 - 16887 * X ^ 3) * h2 + (5933 + 21410 * X
      + 85665 * X ^ 2) * h
  have c := congrArg (coeff (k + 9)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
