import OMAStatements.S_oeis_a116409
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a116409.main :=
  fun | S, G, hS, _, hG, m+4, _ => by
          have f {T : ℚ⟦X⟧} (q : T=S) : 2*S^2*d⁄dX ℚ T=d⁄dX ℚ (S^2)*T := by simp [q];ring
          have L := f (sub_eq_iff_eq_add'.mpr hG)
          simp [hS,←map_ofNat C] at L
          simp only [map_ofNat] at L
          have key : (4-24*X+32*X^2+24*X^3-36*X^4)*(X*d⁄dX ℚ G)+(-8*X+24*X^2+24*X^3-72*X^4)*G = 12*X^3 :=
            mul_left_cancel₀ (ne_of_apply_ne constantCoeff (by simp) : (1+X : ℚ⟦X⟧)≠0) (by linear_combination X*L)
          have h := congr(coeff (m+4) $key)
          cases m <;> simp [←map_ofNat C,add_mul,sub_mul,mul_assoc,coeff_derivative,coeff_X_pow_mul'] at h ⊢ <;> linear_combination h/4
