import OMAStatements.S_oeis_a128652

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a128652.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a128652

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a128652.main := by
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
      C 8 * D (D A) * X ^ 2 - C 64 * D (D A) * X ^ 3 + C 128 * D (D A) * X ^ 4 - C 80 * D A * X
        + C 496 * D A * X ^ 2 - C 704 * D A * X ^ 3 + C 192 * A - C 912 * A * X
        + C 960 * A * X ^ 2 =
      C 112 * X - C 320 * X ^ 2 + C 160 * X ^ 3 := by
    refine mul_left_cancel₀ (a := (C 1 * X ^ 2 - C 24 * X ^ 3 + C 240 * X ^ 4 - C 1280 * X ^ 5 + C 3840 * X ^ 6 - C 6144 * X ^ 7
        + C 4096 * X ^ 8 : ℚ⟦X⟧))
      (ne_of_apply_ne (coeff 2) (by simp [coeff_C_mul, coeff_X_pow])) ?_
    have h := ode S (-4 * X ^ 3 + 32 * X ^ 4 - 64 * X ^ 5)
      (A * (1 - 16 * X + 96 * X ^ 2 - 256 * X ^ 3 + 256 * X ^ 4) - (X - 14 * X ^ 2 + 74 * X ^ 3 - 176 * X ^ 4 + 160 * X ^ 5))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat, map_one] at h h2 ⊢
    linear_combination (-X + 4 * X ^ 2) * h2 + (10 - 56 * X) * h
  have c := congrArg (coeff (k + 4)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 8 * c
