import OMAStatements.S_oeis_a121725

open OMA.S_oeis_a121725 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a121725.main :=
  fun | m+3, _ => by
          have hS : S^2 = R := by
            have hu : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
            rw [S, ← subst_pow hu, sq, ← binomialSeries_add,
              show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, binomialSeries_nat]
            simp [← coe_substAlgHom hu, substAlgHom_X]
          unfold a
          generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
          have hG := (eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
          have o {T V : ℚ⟦X⟧} (h : T=V*S) :
              2*S^2*V*d⁄dX ℚ T=(2*S^2*d⁄dX ℚ V+V*d⁄dX ℚ (S^2))*T := by simp [h];ring
          have L := o (sub_eq_iff_eq_add'.mpr hG)
          simp [hS,R,←map_ofNat C] at L
          simp only [map_ofNat] at L
          have key : (4*X - 40*X^2 - 144*X^3 + 1440*X^4)*d⁄dX ℚ G + (-4 + 288*X^2 - 1440*X^3)*G = 4*X^2 - 72*X^3 := mul_left_cancel₀ (ne_of_apply_ne constantCoeff (by simp) : (1 - 20*X + 100*X^2 : ℚ⟦X⟧) ≠ 0) (by
            linear_combination L)
          have h := congr(coeff (m+5) $key)
          simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_derivative, coeff_X_pow_mul'] at h ⊢
          linear_combination h/4
