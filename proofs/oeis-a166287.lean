import OMAStatements.S_oeis_a166287
open PowerSeries OMA.S_oeis_a166287

theorem OMA.solution : type_of% @OMA.S_oeis_a166287.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have sq : S^2 = R := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow,
      sq (PowerSeries.binomialSeries ℚ _), ← binomialSeries_add,
      show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, binomialSeries_nat, pow_one,
      map_add, map_one, substAlgHom_X]
    ring
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = F
  have h := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 e.symm
  -- Absorb the radicand into the denominator before differentiating.
  let T := 1+2*(1-X)*F
  let V : ℚ⟦X⟧ := 1-X-X^2
  have eq : S*T = V := by
    apply mul_left_cancel₀ (a := S)
    · intro hz
      have := congrArg constantCoeff sq
      simp [R,hz] at this
    rw [← mul_assoc, ← pow_two, sq]
    unfold R T V
    linear_combination h
  have d : 2*V*R*d⁄dX ℚ T + (V*d⁄dX ℚ R-2*R*d⁄dX ℚ V)*T = 0 := by
    rw [← eq, ← sq]
    simp
    ring
  have c := congrArg (coeff (k+6)) d
  cases k <;> simp [R, T, V, ← map_ofNat C, add_mul, sub_mul, mul_add, mul_sub,
    mul_assoc, pow_succ, coeff_derivative, coeff_X] at c ⊢ <;>
    linear_combination c/4