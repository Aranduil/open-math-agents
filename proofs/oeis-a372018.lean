import OMAStatements.S_oeis_a372018
import Mathlib

open PowerSeries

-- The odd part of A satisfies the defining cubic for T after doubling the exponents.
theorem OMA.solution : type_of% @OMA.S_oeis_a372018.main := by
  intro A T ha hA ht hT n
  let B := rescale (-1 : ℚ) A
  let D := A - B
  have hB := congrArg (rescale (-1 : ℚ)) hA
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, rescale_neg_one_X] at hB
  have nz : A + B ≠ 0 := by
    intro h
    have e := congrArg (coeff 0) h
    simp only [map_add, B, coeff_rescale, ha, pow_zero, one_mul, map_zero] at e
    norm_num at e
  have k : D = X * (D^2 + A*B + 3) := by
    apply mul_left_cancel₀ nz
    dsimp only [D, B]
    linear_combination hA - hB
  have z : X*D * (1-X*D)^2 = X^2 * (4-3*(X*D)) := by
    have two : (2 : ℚ⟦X⟧) ≠ 0 := by
      intro h; have e := congrArg constantCoeff h; norm_num [map_ofNat] at e
    apply mul_left_cancel₀ two
    dsimp only [D, B] at k ⊢
    linear_combination (2*X*(1-X*(A-rescale (-1 : ℚ) A)) - X^2*(A-rescale (-1 : ℚ) A)) * k +
      X^2 * (hA + hB)
  let U := expand 2 (by decide) T
  have u := congrArg (expand 2 (by decide) (R := ℚ)) hT
  simp only [map_mul, map_pow, map_one, map_sub, map_ofNat, expand_X] at u
  have eq : X*D = 4*U := by
    have h : 1 - 2*(X*D + 4*U) + (X*D)^2 + X*D*(4*U) + (4*U)^2 + 3*X^2 ≠ 0 := by
      intro h
      have e := congrArg constantCoeff h
      rw [coeff_zero_eq_constantCoeff_apply] at ht
      simp [U, ht] at e
    apply mul_right_cancel₀ h
    dsimp only [U]
    linear_combination z - 4 * u
  have e := congrArg (coeff (2*(n+1))) eq
  rw [← map_ofNat (C : ℚ →+* _) 4, coeff_C_mul, show 2*(n+1) = 2*n+1+1 by omega,
    coeff_succ_X_mul, show 2*n+1+1 = 2*(n+1) by omega] at e
  simp [U, D, B, pow_add, pow_mul] at e
  linarith
