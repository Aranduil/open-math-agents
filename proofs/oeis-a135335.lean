import OMAStatements.S_oeis_a135335

open OMA.S_oeis_a135335 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a135335.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have hS : S^2 = R := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow, pow_two, ← binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  unfold a
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have o {T : ℚ⟦X⟧} (q : T=S) :
      2*S^2*d⁄dX ℚ T=d⁄dX ℚ (S^2)*T := by rw [q];simp;ring
  have L := o (sub_eq_iff_eq_add'.mpr (eq_sub_iff_add_eq.mp hG).symm)
  simp [hS,R,←map_ofNat C] at L
  simp only [map_ofNat] at L
  have key : (4 - 28*X + 64*X^2 - 72*X^3 + 36*X^4 - 16*X^5)*(X*d⁄dX ℚ G) + (-4*X + 56*X^2 - 120*X^3 + 96*X^4 - 56*X^5)*G = 40*X^2 - 60*X^3 + 40*X^4 := by
    linear_combination -X*L
  have h := congrArg (coeff (m+5)) key
  cases m <;> simp [←map_ofNat C,add_mul,sub_mul,mul_assoc,coeff_derivative,coeff_X_pow_mul'] at h ⊢ <;>
    linear_combination h/4
