import OMAStatements.S_oeis_a025258

open PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a025258.main := by
  rintro a _ _ _ _ (_ | _ | _ | _ | _ | _ | m) _
  repeat lia
  -- Remove the unconstrained constant term before taking the convolution.
  let A := mk a - C (a 0)
  have e n : range (n + 5) = {0, n + 2, n + 3, n + 4} ∪ Icc 1 (n + 1) := by grind
  have W : A * A = A + X * (A - X * A) - (X + X * (X * X - X)) := by
    ext (_ | _ | _ | _ | n) <;>
      simp [A, sub_mul, mul_sub, coeff_mul _ (mk a) (mk a),
        Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, coeff_X, -nsmul_eq_mul, *] <;> ring
  -- Eliminate the quadratic term from the differentiated series equation.
  have H := congrArg (d⁄dX ℚ) W
  simp [-nsmul_eq_mul] at H
  set D := d⁄dX ℚ A
  have E : D + A + X * (X * (3 • D + 9 • A + X * (X * D - 2 • A - 6 • D)) - 2 • D - 3 • A) =
      1 + 6 • X ^ 2 + X ^ 4 - 3 • X - X ^ 3 := by grind
  apply_fun coeff (m + 5) at E
  simp [D, A, coeff_derivative, coeff_X, -nsmul_eq_mul] at E
  grind
