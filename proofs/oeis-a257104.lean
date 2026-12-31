import OMAStatements.S_oeis_a257104
import Mathlib

open OMA.S_oeis_a257104 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a257104.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have hS : S^2 = R := by
    have hu : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
    rw [S, ← subst_pow hu, sq, ← binomialSeries_add,
      show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, binomialSeries_nat]
    simp [← coe_substAlgHom hu, substAlgHom_X] <;> ring
  unfold a
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have o {T V : ℚ⟦X⟧} (q : T=V*S) :
      2*S^2*V*d⁄dX ℚ T=(2*S^2*d⁄dX ℚ V+V*d⁄dX ℚ (S^2))*T := by rw [q];simp;ring
  have L := o (sub_eq_iff_eq_add'.mpr hG)
  simp [hS,R,←map_ofNat C] at L
  simp only [map_ofNat] at L
  have key : (-4*X + 28*X^2 - 56*X^3 + 4*X^4 + 64*X^5 - 16*X^6 + 12*X^7)*d⁄dX ℚ G + (8 - 40*X + 24*X^2 + 100*X^3 - 100*X^4 + 12*X^5 + 12*X^6)*G = 8 - 36*X + 12*X^2 + 84*X^3 - 68*X^4 + 12*X^5 + 12*X^6 := mul_left_cancel₀ X_ne_zero (by
    linear_combination L)
  have h := congrArg (coeff (m+7)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4
