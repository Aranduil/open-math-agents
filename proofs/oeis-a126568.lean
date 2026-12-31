import OMAStatements.S_oeis_a126568

open OMA.S_oeis_a126568 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a126568.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS : S^2 = R := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow, sq (PowerSeries.binomialSeries ℚ _), ← binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  unfold a
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have o {T V : ℚ⟦X⟧} (q : T=V*S) :
      2*S^2*V*d⁄dX ℚ T=(2*S^2*d⁄dX ℚ V+V*d⁄dX ℚ (S^2))*T := by rw [q];simp;ring
  have L := o (sub_eq_iff_eq_add'.mpr hG)
  simp [hS,R,←map_ofNat C] at L
  simp only [map_ofNat] at L
  have key : (48 + 48*X - 1956*X^2 + 2760*X^3 - 900*X^4)*(X*d⁄dX ℚ G) + (-120*X - 708*X^2 + 1320*X^3 - 900*X^4)*G = -24*X - 180*X^2 := mul_left_cancel₀ (ne_of_apply_ne constantCoeff (by simp [←map_ofNat C]) : (1 - 5*X : ℚ⟦X⟧) ≠ 0) (by
    linear_combination (2*X+15*X^2)*L)
  have h := congrArg (coeff (m+4)) key
  cases m <;> simp [←map_ofNat C,add_mul,sub_mul,mul_assoc,coeff_derivative,coeff_X_pow_mul'] at h ⊢ <;>
    linear_combination h/12
