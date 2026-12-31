import OMAStatements.S_oeis_a108946_c2
import Mathlib

open OMA.S_oeis_a108946_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a108946_c2.main := by
  intro n
  let e := expand (R := ℚ) 2 two_ne_zero
  let U : ℚ⟦X⟧ := ((1-X)*(1-14*X+X^2))⁻¹
  have hU : U*((1-X)*(1-14*X+X^2)) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
  have hV : e U*((1-X^2)*(1-14*X^2+(X^2)^2)) = 1 := by
    simpa [e, map_ofNat] using congrArg e hU
  have hA : signedSeries = (X^2-4*X+1)*(X^2+X+1)*e U :=
    ((eq_mul_inv_iff_mul_eq (by simp)).2 (by linear_combination (X^2+X+1)*hV)).symm
  have hD : deviationSeries = (1-7*X)*(1-X)*U :=
    ((eq_mul_inv_iff_mul_eq (by simp)).2 (by linear_combination (1-7*X)*hU)).symm
  have hm : mk 1 = (1-14*X+X^2)*U := by
    linear_combination U*(1-14*X+X^2)*mk_one_mul_one_sub_eq_one ℚ - mk 1*hU
  have h1 (f : ℚ⟦X⟧) (m) : coeff (2*m) (e f) = coeff m f := coeff_expand_mul ..
  have h2 (f : ℚ⟦X⟧) (m) (h : ¬2 ∣ m) : coeff m (e f) = 0 := coeff_expand_of_not_dvd _ _ _ h
  have h3 (f : ℚ⟦X⟧) : coeff (2*n+2) (e f) = coeff (n+1) f := h1 f (n+1)
  have hc (m) : c m = coeff (m+2) ((24:ℕ)•(X*(X*e triangularSeries))-X*e deviationSeries-1) := by
    rw [show (24:ℕ)•(X*(X*e triangularSeries))-X*e deviationSeries-1
        = X*(X*signedSeries)-(4:ℕ)•(X*signedSeries)-signedSeries by
      rw [hA, hD, show triangularSeries = X*U from rfl]
      simp [e, map_ofNat]
      linear_combination hV]
    simp [c, a, -nsmul_eq_mul]
    ring
  have hd (m) : d m = -coeff (m+2) ((1+X+X*X)*e (mk 1)) := by
    rw [show (1+X+X*X)*e (mk 1) = X*(X*signedSeries)+(4:ℕ)•(X*signedSeries)+signedSeries by
      rw [hA, hm]
      simp [e, map_ofNat]
      ring]
    simp [d, a, -nsmul_eq_mul]
    ring
  simp (disch := omega) [-nsmul_eq_mul, hc, hd, h1, h2, h3, add_mul, mul_assoc, triangular, deviation]
  norm_num
