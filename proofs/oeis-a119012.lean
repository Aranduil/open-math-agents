import OMAStatements.S_oeis_a119012

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a119012.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a119012

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a119012.main := by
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
      C 24 * D (D (D A)) * X ^ 2 - C 84 * D (D (D A)) * X ^ 3 - C 48 * D (D (D A)) * X ^ 4
        - C 112 * D (D A) * X + C 200 * D (D A) * X ^ 2 - C 88 * D (D A) * X ^ 3 + C 160 * D A
        - C 336 * D A * X + C 8 * D A * X ^ 2 + C 320 * A - C 8 * A * X =
      0 := by
    refine mul_left_cancel₀ (a := (-(1-3*X-2*X^2+X^3)^2*(1-4*X)^3*(2+X)^3 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (1 - 3 * X - 2 * X ^ 2 + X ^ 3)
      (A * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3) - (-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    have h3 := congrArg D h2
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2 h3
    simp only [map_ofNat] at h h2 h3 ⊢
    linear_combination (-3*X^2*(1-3*X-2*X^2+X^3)*(1-4*X)^2*(2+X)^2) * h3 + (56 * X
      - 680 * X ^ 2 + 2180 * X ^ 3 + 391 * X ^ 4 - 6396 * X ^ 5 - 3683 * X ^ 6 + 768 * X ^ 7
      + 560 * X ^ 8) * h2 + (-80 + 1136 * X - 4478 * X ^ 2 - 256 * X ^ 3 + 16896 * X ^ 4
      + 10508 * X ^ 5 - 2220 * X ^ 6 - 1904 * X ^ 7) * h
  have c := congrArg (coeff (k + 4)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
