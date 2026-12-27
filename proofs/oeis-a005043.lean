import OMAStatements.S_oeis_a005043

open Polynomial OMA.S_oeis_a005043 in
theorem OMA.solution : type_of% @OMA.S_oeis_a005043.main := by
  let Q : ℤ[X] := 1 + X + X ^ 2
  let B (n : ℕ) := (1-X) * Q^n
  -- Extract the recurrence as the zero coefficient of XG' - (n+2)G.
  have recurrence (n : ℕ) : ((n:ℤ)+3) * (B (n+2)).coeff (n+2) =
      ((n:ℤ)+1) * (2 * (B (n+1)).coeff (n+1) + 3 * (B n).coeff n) := by
    let G := (-C ((n:ℤ)+3) + C ((n:ℤ)+1)*(X+X^2) - C ((n:ℤ)+2)*X^3) * Q^(n+1)
    have cert : X * derivative G - C ((n:ℤ)+2) * G =
        C ((n:ℤ)+2) * (C ((n:ℤ)+3) * B (n+2) -
          C ((n:ℤ)+1) * (C 2 * (X * B (n+1)) + C 3 * (X^2 * B n))) := by
      unfold G B
      rw [derivative_mul, derivative_pow_succ]
      simp only [derivative_sub, derivative_add, derivative_mul, derivative_neg,
        derivative_C, derivative_X, derivative_pow, Q, derivative_one, Nat.cast_ofNat,
        pow_add]
      simp only [map_add, map_one, map_ofNat, map_natCast]
      ring
    have h := congrArg (fun p : ℤ[X] => p.coeff (n+2)) cert
    rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul, coeff_C_mul, coeff_sub,
      coeff_C_mul, coeff_C_mul, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_X_pow_mul] at h
    push_cast at h
    apply mul_left_cancel₀ (show (n:ℤ)+2 ≠ 0 by omega)
    linear_combination -h
  have eq (n : ℕ) : riordan n = ((B n).coeff n : ℚ) := by
    induction n using Nat.twoStepInduction with
    | more n h g =>
      rw [riordan, h, g]
      have h := recurrence n
      qify at h
      field_simp
      linarith
    | _ => norm_num [riordan, B, Q, sub_mul, add_mul, coeff_X_mul, coeff_one]
  rintro (_|n) hn
  · omega
  rw [eq]
  simp [B, Q, sub_mul, coeff_X_mul, trinomialCentral, trinomialNext]
