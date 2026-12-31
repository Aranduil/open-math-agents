import OMAStatements.S_oeis_a076035
-- Credit: @Heart-galaxy
open PowerSeries OMA.S_oeis_a076035
theorem OMA.solution : type_of% @OMA.S_oeis_a076035.main := by
  intro n hn
  rw [a, b, ← sub_eq_zero, ← coeff_C_mul, ← map_sub]
  trans coeff n (C (-3))
  · apply congrArg
    have h := PowerSeries.mul_inv_cancel denominator (by simp [denominator])
    simp only [denominator, map_neg, map_ofNat] at *
    linear_combination -3*h
  simp [coeff_C, hn.ne']
