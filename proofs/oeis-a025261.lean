import OMAStatements.S_oeis_a025261

/-! Expand the first four coefficients and the general convolution in a single case split. Eliminate the quadratic term using the derivative and recover the desired coefficient by a linear combination of the coefficient identities.
Based on the earlier proof in the Left to Solve repository. -/
open PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a025261.main := by
  rintro a _ _ _ h (_|_|_|_|_|_|m) _
  repeat lia
  let B := mk (a <| · + 1)
  have H n : a (n + 4) = ∑ x ∈ range (n + 1), a (x + 1) * a (n + 2 - x + 1) := by
    rw [h _ le_add_self]
    apply sum_nbij' (· - 1) (· + 1) <;> grind
  have w : X * (X * (B * B)) = X * (B + X * (B + B + B - X * (B + B))) - (X + X + X + X * (X * X - X - X)) := by
    ext (_ | _ | _ | _ | n) <;> simp [B, H, *, coeff_mul _ B, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, coeff_X] <;> ring
  have g := congr(d⁄dX ℚ $w)
  simp at g
  set D := d⁄dX ℚ B
  have E := congrArg (coeff (m + 6)) (by linear_combination X * ((2 * X * B + 2 * X ^ 2 - 1 - 3 * X) * g - (4 * B + 4 * X * D + 8 * X - 6) * w) : X * (B + X * (D + X * (X * (8 • B + 13 • D + X * (X * (4 • D) - 4 • B - 16 • D)) - 6 • D) - 3 • B)) = 3 • X + 21 • X ^ 3 + 2 • X ^ 5 - 13 • X ^ 2 - 5 • X ^ 4)
  simp [B, D, coeff_derivative, coeff_X, coeff_X_pow, -nsmul_eq_mul] at E ⊢
  linear_combination E
