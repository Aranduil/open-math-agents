import OMAStatements.S_oeis_a126180

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a126180.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a126180

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a126180.main := by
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
      -C 1912 * D (D A) * X + C 18480 * D (D A) * X ^ 2 - C 51608 * D (D A) * X ^ 3
        + C 35040 * D (D A) * X ^ 4 + C 11928 * D A - C 102228 * D A * X
        + C 255096 * D A * X ^ 2 - C 134220 * D A * X ^ 3 + C 53676 * A - C 308628 * A * X
        + C 198360 * A * X ^ 2 =
      C 72936 * X ^ 2 - C 153936 * X ^ 3 := by
    refine mul_left_cancel₀ (a := (-2 + 39 * X - 304 * X ^ 2 + 1209 * X ^ 3 - 2602 * X ^ 4 + 2985 * X ^ 5 - 1700 * X ^ 6
        + 375 * X ^ 7 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (2 - 15 * X + 32 * X ^ 2 - 15 * X ^ 3)
      (A * (2 - 12 * X + 10 * X ^ 2) - (-2 + 21 * X - 73 * X ^ 2 + 99 * X ^ 3 - 45 * X ^ 4))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (478 * X - 4620 * X ^ 2 + 12902 * X ^ 3 - 8760 * X ^ 4) * h2 + (-2982
      + 32727 * X - 102004 * X ^ 2 + 77355 * X ^ 3) * h
  have c := congrArg (coeff (k + 5)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
