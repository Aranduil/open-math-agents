import OMAStatements.S_oeis_a025269

open PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a025269.main := by
  rintro a _ _ _ _ _ (_ | _ | _ | _ | _ | m) _
  repeat lia
  -- Remove the unconstrained constant term before taking the convolution.
  let A := mk a - C (a 0)
  have e n : range (n + 6) = {0, n + 5} ∪ Icc 1 (n + 4) := by grind
  let P : ℚ⟦X⟧ := X + X - 3 • X ^ 2 - 3 • X ^ 3 - 4 • X ^ 4
  have W : A * A = A - P := by
    ext (_ | _ | _ | _ | _ | n) <;>
      simp [A, P, sub_mul, mul_sub, coeff_mul _ (mk a) (mk a),
        Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, coeff_X, -nsmul_eq_mul, *] <;> ring
  -- Eliminate the quadratic term from the differentiated series equation.
  have H := congrArg (d⁄dX ℚ) W
  simp at H
  have E : d⁄dX ℚ A - 4 • (P * d⁄dX ℚ A) =
      d⁄dX ℚ P - 2 • (d⁄dX ℚ P * A) := by grind
  apply_fun coeff (m + 4) at E
  simp [P, A, sub_mul, add_mul, pow_succ, mul_assoc, smul_mul_assoc, coeff_derivative,
    coeff_X, -nsmul_eq_mul] at E
  grind
