import OMAStatements.S_oeis_a273343

open OMA.S_oeis_a273343 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a273343.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS : S^2 = 1 - 4*X + 2*X^2 + X^4 := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow, sq (binomialSeries ℚ _ : ℚ⟦X⟧), ← binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X, R]
    ring
  unfold a
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have o {T V : ℚ⟦X⟧} (q : T=V*S) :
      2*S^2*V*d⁄dX ℚ T=(2*S^2*d⁄dX ℚ V+V*d⁄dX ℚ (S^2))*T := by rw [q];simp;ring
  have L := o (sub_eq_iff_eq_add'.mpr hG)
  simp [hS,←map_ofNat C] at L
  simp only [map_ofNat] at L
  have key : (4*X - 20*X^2 + 20*X^3 + 8*X^4 - 4*X^5 - 4*X^6 - 4*X^7)*d⁄dX ℚ G + (8*X - 8*X^2 - 28*X^3 + 4*X^4 + 4*X^5 + 12*X^6)*G = 16*X^4 - 12*X^5 + 12*X^6 := mul_left_cancel₀ (fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h : (1 - X : ℚ⟦X⟧) ≠ 0) (by
    linear_combination -X*L)
  have h := congrArg (coeff (m+10)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4
