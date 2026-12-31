import OMAStatements.S_oeis_a250307

open OMA.S_oeis_a250307 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a250307.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have hS : S^2 = R := by
    have h : HasSubst (R-1) := .of_constantCoeff_zero' (by simp [R])
    rw [S, ← subst_pow h, sq, ← binomialSeries_add, show (1/2+1/2:ℚ)=(1:ℕ) by norm_num, binomialSeries_nat]
    simp [← coe_substAlgHom h, substAlgHom_X]
  unfold a
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have o {T : ℚ⟦X⟧} (q : T=S) :
      2*S^2*d⁄dX ℚ T=d⁄dX ℚ (S^2)*T := by rw [q];simp;ring
  have L := o (sub_eq_iff_eq_add'.mpr (eq_sub_iff_add_eq.mp hG).symm)
  simp [hS,R,←map_ofNat C] at L
  simp only [map_ofNat] at L
  have key : (8 - 108*X + 448*X^2 - 688*X^3 + 256*X^4)*(X*d⁄dX ℚ G) + (-12*X + 272*X^2 - 768*X^3 + 256*X^4)*G = 12*X + 72*X^2 := by
    linear_combination -X*L
  have h := congrArg (coeff (m+4)) key
  cases m <;> simp [←map_ofNat C,add_mul,sub_mul,mul_assoc,coeff_derivative,coeff_X_pow_mul'] at h ⊢ <;>
    linear_combination h/4
