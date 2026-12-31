import OMAStatements.S_oeis_a104624
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a104624.main := fun
  | S,G,h1,_,h2,m+3,_ => by
    have e := eq_sub_iff_add_eq.mp h2
    have L : 2*S^2*d⁄dX ℚ S=d⁄dX ℚ (S^2)*S := by simp;ring
    rw [h1,←e] at L
    simp [←map_ofNat C] at L
    simp only [map_ofNat] at L
    have q : (2*X+2*X^2+8*X^3+8*X^4)*d⁄dX ℚ G-(8*X^2+8*X^3)*G = -4*X-4*X^2 := by
      linear_combination (X+X^2)*L
    have h := congr(coeff (m+3) $q)
    cases m <;> simp [←map_ofNat C,add_mul,sub_mul,mul_assoc,coeff_X_pow_mul',coeff_derivative,coeff_X,coeff_X_pow] at h ⊢ <;> linarith
