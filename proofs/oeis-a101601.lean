import OMAStatements.S_oeis_a101601

/-!
Proof. S ^ 2 = R, and the generating function G satisfies D G = A + B S with polynomials A, B, D.
Differentiating both identities and eliminating S and its derivative gives one first order linear
equation T : p1 G' + p0 G = q with polynomial coefficients, namely the combination
2 R B (D G)' - (2 R B' + B R') (D G - A - B S) + B^2 S (S^2)' - 2 B^2 S' (S^2 - R).
The stated recurrence is the coefficient of X^(m + K) in a polynomial multiple of T (and of the
derivatives of T when the coefficients of the recurrence have degree above one in n); where the
multiplier is a rational function, its denominator is cancelled first.
-/

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a101601.main := by
  intro S c G hS _ hc h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hG : (216*X^3)*G = 4 - 36*X + (-4 + 12*X)*S := by
    rw [h3]
    linear_combination (1 - 2*S + S^2 + 6*X*c - 6*X*S*c + 36*X^2*c^2)*hc + (3 - S)*hS
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at h1 h2
  have key : d⁄dX ℚ G*(X-15*X^2+36*X^3) + G*(3-36*X+54*X^2) = 3 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (1728 : ℚ⟦X⟧) ≠ 0 from
        fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (pow_ne_zero 2 X_ne_zero))
    linear_combination (8-120*X+288*X^2)*h2 + (72-432*X)*hG -
      (4-12*X)^2*(S*h1-2*d⁄dX ℚ S*hS)
  have h := congrArg (coeff (m+2)) key
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
