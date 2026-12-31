import OMAStatements.S_oeis_a025256

open PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a025256.main := by
  rintro a _ _ _ _ (_ | _ | _ | _ | _ | _ | m) _
  repeat lia
  -- Remove the unconstrained constant term before taking the convolution.
  let A := mk a - C (a 0)
  have e n : range (n + 5) = {0, n + 2, n + 3, n + 4} ∪ Icc 1 (n + 1) := by grind
  have W : A * A = A + X * (A + X * A) - (X + X * (X + X * (X + X + X))) := by
    ext (_ | _ | _ | _ | n) <;>
      simp [A, sub_mul, mul_sub, coeff_mul _ (mk a) (mk a),
        Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, coeff_X, -nsmul_eq_mul, *] <;> ring
  -- Eliminate the quadratic term from the differentiated series equation.
  have H := congrArg (d⁄dX ℚ) W
  simp [-nsmul_eq_mul] at H
  set D := d⁄dX ℚ A
  have E : D + A + X * (A - 2 • D + X * (15 • A - D + X * (X * D - 10 • D - 2 • A))) =
      1 + X + 6 • X ^ 2 + X ^ 3 - 3 • X ^ 4 := by grind
  apply_fun coeff (m + 5) at E
  simp [D, A, coeff_derivative, coeff_X, -nsmul_eq_mul] at E
  grind
