import OMAStatements.S_oeis_a141342

open OMA.S_oeis_a141342 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a141342.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have hS : S^2 = R := by
    have h : HasSubst (R-1) := .of_constantCoeff_zero' (by simp [R])
    rw [S, ← subst_pow h, sq, ← binomialSeries_add, show (1/2+1/2:ℚ)=(1:ℕ) by norm_num, binomialSeries_nat]
    simp [← coe_substAlgHom h, substAlgHom_X]
  unfold a
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have o {T V : ℚ⟦X⟧} (q : T=V*S) :
      2*S^2*V*d⁄dX ℚ T=(2*S^2*d⁄dX ℚ V+V*d⁄dX ℚ (S^2))*T := by rw [q];simp;ring
  have L := o (sub_eq_iff_eq_add'.mpr hG)
  simp [hS,R,←map_ofNat C] at L
  simp only [map_ofNat] at L
  have key : (2 + 8*X - 58*X^2 - 48*X^3 - 8*X^4)*(X*d⁄dX ℚ G) + (-2 - 24*X + 14*X^2 + 24*X^3)*G = -2 - 24*X - 4*X^2 := by
    linear_combination -L
  have h := congrArg (coeff (m+4)) key
  cases m <;> simp [←map_ofNat C,add_mul,sub_mul,mul_assoc,coeff_derivative,coeff_X_pow_mul'] at h ⊢ <;>
    linear_combination h/2
