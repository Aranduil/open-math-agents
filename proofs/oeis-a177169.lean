import OMAStatements.S_oeis_a177169


/- This finite-difference proof follows @science-prince's treatment of A177199
in proofs/oeis-a177199.lean, including the square method of @qitanda in
#269797. Lean proof sources under Apache-2.0. -/

open OMA.S_oeis_a177169 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a177169.main := by
  let A := mk a
  let F := 1 + 6*X + X*(A*A) - A
  let B := 1 - 2*X*A
  let G : ℤ⟦X⟧ := 1 - 5*X - 20*X^2 + 32*X^3
  -- The residual coefficients start at degree two and remain constant.
  have q : F - X*F = 2*X^2 := by
    ext (_|_|_|n) <;>
      simp [← map_ofNat C, -eq_intCast, F, A, a, coeff_mul _ (mk a),
        Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range]
  have s : (1-X)*(B*B) = G := by
    unfold B G
    unfold F at q
    linear_combination 4*X*q
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg (coeff (m+4)) (show
      2*(1-X)*G*d⁄dX ℤ B = ((1-X)*d⁄dX ℤ G + G)*B by rw [← s]; simp; ring)
  simp [← map_ofNat C, G, add_mul, sub_mul, mul_assoc, coeff_X_pow_mul',
    coeff_derivative, -eq_intCast] at h
  simp [← map_ofNat C, A, B, sub_mul, mul_assoc, -eq_intCast] at h ⊢
  linarith only [h]
