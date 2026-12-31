import OMAStatements.S_oeis_a182892

open OMA.S_oeis_a182892 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a182892.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS : S^2 = 1 - 2*X - X^2 - 2*X^3 + X^4 := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow, sq (binomialSeries ℚ _ : ℚ⟦X⟧), ← binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X, R]
    ring
  unfold a
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have o {T : ℚ⟦X⟧} (q : T=S) :
      2*S^2*d⁄dX ℚ T=d⁄dX ℚ (S^2)*T := by rw [q];simp;ring
  have L := o (sub_eq_iff_eq_add'.mpr hG)
  simp [hS,←map_ofNat C] at L
  simp only [map_ofNat] at L
  have key : (2 + 2*X - 36*X^2 + 20*X^3 + 20*X^4 + 104*X^5 + 26*X^6 + 26*X^7 - 20*X^8)*(X*d⁄dX ℚ G) + (-2*X - 8*X^2 + 10*X^3 + 14*X^4 + 84*X^5 + 82*X^6 + 56*X^7 - 20*X^8)*G = -4*X^2 - 14*X^3 + 32*X^4 + 12*X^5 + 10*X^6 := by
    linear_combination (X + 5*X^2)*L
  have h := congrArg (coeff (m+8)) key
  cases m <;> simp [←map_ofNat C,add_mul,sub_mul,mul_assoc,coeff_derivative,coeff_X_pow_mul'] at h ⊢ <;>
    linear_combination h/2
