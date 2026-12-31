import OMAStatements.S_oeis_a191313

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a191313.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a191313

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a191313.main := by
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
      C 12 * D (D A) * X - C 48 * D (D A) * X ^ 2 + C 12 * D (D A) * X ^ 3
        + C 168 * D (D A) * X ^ 4 - C 240 * D (D A) * X ^ 5 + C 96 * D (D A) * X ^ 6
        - C 40 * D A + C 88 * D A * X + C 8 * D A * X ^ 2 + C 184 * D A * X ^ 3
        - C 688 * D A * X ^ 4 + C 448 * D A * X ^ 5 + C 40 * A + C 40 * A * X
        - C 264 * A * X ^ 2 - C 64 * A * X ^ 3 + C 320 * A * X ^ 4 =
      -C 112 * X := by
    refine mul_left_cancel₀ (a := (-1 + 6 * X - 6 * X ^ 2 - 32 * X ^ 3 + 87 * X ^ 4 - 30 * X ^ 5 - 152 * X ^ 6 + 240 * X ^ 7
        - 144 * X ^ 8 + 32 * X ^ 9 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3)
      (A * (2 - 10 * X + 10 * X ^ 2 + 26 * X ^ 3 - 68 * X ^ 4 + 56 * X ^ 5 - 16 * X ^ 6) - (-1 + 4 * X + X ^ 2 - 16 * X ^ 3 + 12 * X ^ 4))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (-3 * X + 3 * X ^ 2 + 12 * X ^ 3 - 12 * X ^ 4) * h2 + (10 - 22 * X
      - 70 * X ^ 2 + 100 * X ^ 3) * h
  have c := congrArg (coeff (k + 4)) q
  rcases k with _ | _ | k <;>
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 4 * c
