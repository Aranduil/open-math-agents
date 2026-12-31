import OMAStatements.S_oeis_a228404

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a228404.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a228404

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a228404.main := by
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
      -C 20 * D (D A) * X - C 20 * D (D A) * X ^ 2 - C 20 * D (D A) * X ^ 3
        - C 20 * D (D A) * X ^ 4 - C 20 * D (D A) * X ^ 5 - C 20 * D (D A) * X ^ 6
        + C 109200 * D (D A) * X ^ 7 + C 80 * D A + C 40 * D A * X + C 80096 * D A * X ^ 3
        - C 416672 * D A * X ^ 4 + C 520512 * D A * X ^ 5 - C 600600 * D A * X ^ 6 + C 320 * A
        + C 960 * A * X + C 2880 * A * X ^ 2 + C 329984 * A * X ^ 3 - C 994080 * A * X ^ 4
        + C 1092000 * A * X ^ 5 =
      C 120 * X ^ 2 + C 480 * X ^ 3 + C 1320 * X ^ 4 + C 242568 * X ^ 5 - C 291864 * X ^ 6
        + C 988008 * X ^ 7 - C 1033128 * X ^ 8 := by
    refine mul_left_cancel₀ (a := (1 - 2 * X + 2 * X ^ 2 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (-1 + 2 * X - 2 * X ^ 2)
      (A * (2) - (1 - 4 * X + 4 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (5 * X + 25 * X ^ 2 + 105 * X ^ 3 + 425 * X ^ 4 + 1705 * X ^ 5
      + 6825 * X ^ 6) * h2 + (-20 - 80 * X - 270 * X ^ 2 - 20894 * X ^ 3 + 21442 * X ^ 4
      - 40950 * X ^ 5) * h
  have c := congrArg (coeff (k + 9)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
