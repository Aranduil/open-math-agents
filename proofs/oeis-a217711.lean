import OMAStatements.S_oeis_a217711

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a217711.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a217711

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a217711.main := by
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
      -C 100 * D (D A) * X - C 100 * D (D A) * X ^ 2 + C 4752 * D (D A) * X ^ 3
        - C 7616 * D (D A) * X ^ 4 - C 13568 * D (D A) * X ^ 5 + C 13256 * D A
        - C 189020 * D A * X + C 1045160 * D A * X ^ 2 - C 2548800 * D A * X ^ 3
        + C 2176384 * D A * X ^ 4 - C 105248 * A * X + C 572928 * A * X ^ 2
        - C 1091584 * A * X ^ 3 =
      C 51824 * X ^ 3 + C 271200 * X ^ 4 := by
    refine mul_left_cancel₀ (a := (1 - 22 * X + 202 * X ^ 2 - 988 * X ^ 3 + 2704 * X ^ 4 - 3904 * X ^ 5 + 2304 * X ^ 6 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (1 - 10 * X + 34 * X ^ 2 - 36 * X ^ 3)
      (A * (2 - 24 * X + 96 * X ^ 2 - 128 * X ^ 3) - (-1 + 12 * X - 52 * X ^ 2 + 88 * X ^ 3 - 32 * X ^ 4))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (-25 * X - 125 * X ^ 2 + 688 * X ^ 3 + 848 * X ^ 4) * h2 + (3314
      - 34649 * X + 119444 * X ^ 2 - 141536 * X ^ 3) * h
  have c := congrArg (coeff (k + 7)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
