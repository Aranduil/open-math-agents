import OMAStatements.S_oeis_a114464
open PowerSeries OMA.S_oeis_a114464

noncomputable abbrev D := d⁄dX ℚ

lemma o (S V T) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a114464.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat]
    simp [R, substAlgHom_X]
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (1 - X + 3 * X ^ 2 - X ^ 3 + (-1 + X) * S) * (2)⁻¹ with e
  have q : (-4+20 * X-24 * X ^ 2+24 * X ^ 3-20 * X ^ 4+4 * X ^ 5)*D A+(-12+32 * X-40 * X ^ 2+48 * X ^ 3-12 * X ^ 4)*A =
      -C 4 + C 24 * X ^ 2 - C 16 * X ^ 3 + C 12 * X ^ 4 := by
    have h := o S (-1 + X) (A * (2) - (1 - X + 3 * X ^ 2 - X ^ 3)) (by rw [e, mul_assoc]; simp [map_ofNat])
    simp [s,R,←map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination h
  ring_nf at q
  have c := congrArg (coeff (k + 5)) q
  simp [←map_ofNat C,coeff_X_pow_mul',coeff_X,coeff_X_pow,coeff_derivative] at c ⊢
  linear_combination -1 / 4 * c
