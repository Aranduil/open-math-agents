import OMAStatements.S_oeis_a228771

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a228771.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a228771

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a228771.main := by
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
      -C 2608 * D (D A) * X - C 2608 * D (D A) * X ^ 2 + C 289460 * D (D A) * X ^ 3
        - C 1640180 * D (D A) * X ^ 4 + C 3233248 * D (D A) * X ^ 5
        - C 1877312 * D (D A) * X ^ 6 + C 271884 * D A - C 2899092 * D A * X
        + C 10534980 * D A * X ^ 2 - C 14556396 * D A * X ^ 3 + C 5789640 * D A * X ^ 4
        - C 736608 * D A * X ^ 5 + C 1087536 * A - C 8861880 * A * X + C 22440000 * A * X ^ 2
        - C 19964880 * A * X ^ 3 + C 8881440 * A * X ^ 4 =
      C 800004 * X ^ 2 - C 6569148 * X ^ 3 + C 17861472 * X ^ 4 - C 16062192 * X ^ 5
        + C 8582928 * X ^ 6 - C 4592256 * X ^ 7 := by
    refine mul_left_cancel₀ (a := (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4)
      (A * (2 - 10 * X + 8 * X ^ 2) - (-1 + 9 * X - 27 * X ^ 2 + 35 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (-652 * X - 6520 * X ^ 2 + 29333 * X ^ 3) * h2 + (67971 - 120858 * X
      - 120489 * X ^ 2) * h
  have c := congrArg (coeff (k + 8)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
