import OMAStatements.S_oeis_a176006

open PowerSeries OMA.S_oeis_a176006

theorem OMA.solution : type_of% @OMA.S_oeis_a176006.main := by
  have sub : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have sq : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom sub, ← map_pow, pow_two, ← binomialSeries_add,
      add_halves, ← Nat.cast_one (R := ℚ), binomialSeries_nat]
    simp [substAlgHom_X]
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (3 - X - S) * (2 - 2 * X)⁻¹ with defA
  have root : S = 3 - X - A * (2 - 2 * X) := by
    rw [defA, mul_assoc, PowerSeries.inv_mul_cancel]
    · ring
    · simp [map_ofNat]
  let D := d⁄dX ℚ
  have h : 2 * S^2 * D S = D (S^2) * S := by simp [D]; ring
  rw [sq, root] at h
  simp [D, R, ← map_ofNat C] at h
  simp only [map_ofNat] at h
  ring_nf at h
  have c := congr(coeff (k+2) $h)
  cases k <;> simp [← map_ofNat C, coeff_mul_X_pow', coeff_X_pow_mul', coeff_derivative, coeff_X] at c ⊢ <;>
    linear_combination -c/4
