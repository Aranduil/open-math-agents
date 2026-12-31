import OMAStatements.S_oeis_a118974

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a118974.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a118974

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a118974.main := by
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
      C 136 * D (D (D A)) * X ^ 3 - C 612 * D (D (D A)) * X ^ 4 + C 204 * D (D (D A)) * X ^ 5
        + C 272 * D (D (D A)) * X ^ 6 - C 792 * D (D A) * X ^ 2 + C 2544 * D (D A) * X ^ 3
        - C 372 * D (D A) * X ^ 4 + C 456 * D (D A) * X ^ 5 + C 2064 * D A * X
        - C 6000 * D A * X ^ 2 + C 672 * D A * X ^ 3 - C 192 * D A * X ^ 4 - C 2064 * A
        + C 6720 * A * X - C 720 * A * X ^ 2 + C 48 * A * X ^ 3 =
      -C 96 * X ^ 4 - C 576 * X ^ 5 := by
    refine mul_left_cancel₀ (a := ((X + 2) ^ 4 * (X ^ 2 + 1) ^ 2 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (-2 * X - X ^ 2 - 2 * X ^ 3 - X ^ 4)
      (A * (8 - 6 * X ^ 2 - 2 * X ^ 3) - (2 * X - 3 * X ^ 2 - 4 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    have h3 := congrArg D h2
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2 h3
    simp only [map_ofNat] at h h2 h3 ⊢
    linear_combination (-17 * X ^ 2 * (X + 2) ^ 2 * (X ^ 2 + 1)) * h3 + (2 * X * (X
      + 2) * (109 * X ^ 3 + 150 * X ^ 2 + 92 * X + 116)) * h2 + (-1032 - 1544 * X
      - 2272 * X ^ 2 - 2244 * X ^ 3 - 810 * X ^ 4) * h
  have c := congrArg (coeff (k + 6)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination c / 4
