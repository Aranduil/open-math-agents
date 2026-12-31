import OMAStatements.S_oeis_a177126


/- This finite-difference proof follows @science-prince's treatment of A177199
in proofs/oeis-a177199.lean, including the square method of @qitanda in
#269797. Lean proof sources under Apache-2.0. -/

open OMA.S_oeis_a177126 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a177126.main := fun
  | 5,_ => by decide +kernel
  | m+6,_ => by
    let A := mk a
    let F := 1 + 9*X + X*(A*A) - A
    let B := 1 - X - 2*X*(1-X)*A
    let G : ℤ⟦X⟧ := 1 - 6*X - 27*X^2 + 56*X^3 - 28*X^4
    -- The residual coefficients start at degree two and decrease by one.
    have q : F - 2*(X*F) + X^2*F = -3*X^2 + 2*X^3 := by
      ext (_|_|_|_|n) <;>
        simp [← map_ofNat C, -eq_intCast, F, A, a, coeff_X_pow_mul', coeff_mul _ (mk a),
          Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range, sum_add_distrib] <;> ring
    have s : B*B = G := by
      unfold B G
      unfold F at q
      linear_combination 4*X*q
    have h := congrArg (coeff (m+6)) (show
        2*G*d⁄dX ℤ B = d⁄dX ℤ G * B by rw [← s]; simp; ring)
    simp [← map_ofNat C, A, B, G, add_mul, sub_mul, mul_assoc, coeff_X_pow_mul',
      coeff_derivative, coeff_X, -eq_intCast] at h ⊢
    linarith only [congrArg (fun z : ℤ => ((m : ℤ)+6)*z) h]
