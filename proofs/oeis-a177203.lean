import OMAStatements.S_oeis_a177203

/-
OEIS A177203 (Richard Choulet), six-term recurrence of R. J. Mathar.
https://oeis.org/A177203 (OEIS Foundation, CC BY-SA 4.0 for entry text).
See also Georg Fischer's family derivation at https://oeis.org/A176604/a176604_2.txt

Credit: @science-prince, shorter Lean proof with direct coefficient extraction.
Statement and first proof by @jleguina (#13976, #22385). Earlier revisions
by @VashaTS, @uwe-schwarz and @oneski (#50791, #172106, #218819).
Source: https://github.com/lefttosolve2/open-math-agents/blob/2e9f2a8c587640289590f5a6eb54151bcd0822f4/proofs/oeis-a177203.lean
The finite-difference argument adapts @science-prince's related proof in #281969.
Lean code under Apache-2.0. Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-/


/- This finite-difference proof follows @science-prince's treatment of A177199
in proofs/oeis-a177199.lean, including the square method of @qitanda in
#269797. Lean proof sources under Apache-2.0. -/

open OMA.S_oeis_a177203 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a177203.main := by
  let A := mk a
  let F := 1 + 9*X + X*(A*A) - A
  let B := 1 - X - 2*X*(1-X)*A
  let G : ℤ⟦X⟧ := 1 - 6*X - 27*X^2 + 72*X^3 - 36*X^4
  -- The residual coefficients start at degree two and increase by one.
  have q : F - 2*(X*F) + X^2*F = X^2 := by
    ext (_|_|_|_|n) <;>
      simp [← map_ofNat C, -eq_intCast, F, A, a, coeff_X_pow_mul', coeff_mul _ (mk a),
        Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range] <;> ring
  have s : B*B = G := by
    unfold B G
    unfold F at q
    linear_combination 4*X*q
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg (coeff (m+5)) (show
      2*G*d⁄dX ℤ B = d⁄dX ℤ G * B by rw [← s]; simp; ring)
  simp [← map_ofNat C, G, add_mul, sub_mul, mul_assoc, coeff_X_pow_mul',
    coeff_derivative, -eq_intCast] at h
  simp [← map_ofNat C, A, B, sub_mul, mul_assoc, coeff_X, -eq_intCast] at h ⊢
  linarith only [h]
