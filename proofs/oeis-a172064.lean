import OMAStatements.S_oeis_a172064
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a172064.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k

  -- Clear the Catalan power and rationalize the denominator before differentiating.
  have aux : (2*X)^7 * (G * (3*S-1+4*X)) = 2*(1-S)^7 := by
    rw [h3, mul_left_comm, ← mul_pow, h2]
  have hD : (4-14*X-8*X^2)*X^7*G = (1-6*X+8*X^2+2*X^3-2*X^4)*S - (1-8*X+18*X^2-6*X^3-8*X^4) := by
    have num : (3*S+1-4*X)*(1-S)^7 = 128*((1-6*X+8*X^2+2*X^3-2*X^4)*S - (1-8*X+18*X^2-6*X^3-8*X^4)) := by
      clear * - h1
      grind only
    apply mul_left_cancel₀ (show (256 : ℚ⟦X⟧) ≠ 0 from
        fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)
    linear_combination (3*S+1-4*X)*aux - 1152*X^7*G*h1 + 2*num
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-2*X + 19*X^2 - 54*X^3 + 28*X^4 + 50*X^5 - 6*X^6 - 8*X^7) + G * (-14 + 124*X - 316*X^2 + 108*X^3 + 282*X^4 - 4*X^5 - 36*X^6) = -14 - 4*X := by
    apply mul_left_cancel₀ (mul_ne_zero (show (4-16*X : ℚ⟦X⟧) ≠ 0 from
        fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (pow_ne_zero 6 X_ne_zero))
    let Q : ℚ⟦X⟧ := 1-6*X+8*X^2+2*X^3-2*X^4
    let Q' : ℚ⟦X⟧ := -6+16*X+6*X^2-8*X^3
    linear_combination -(2*(1-4*X)*Q*e2 - 2*((1-4*X)*Q'-2*Q)*hD + Q^2*(S*e1 - 2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  have d2 := congrArg (d⁄dX ℚ) d1
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1 d2
  have h : (d⁄dX ℚ) ((d⁄dX ℚ) (d⁄dX ℚ G)) * (6*X^3 - 21*X^4 - 12*X^5) + (d⁄dX ℚ) (d⁄dX ℚ G) * (82*X^2 - 338*X^3 - 230*X^4) + d⁄dX ℚ G * (224*X - 1502*X^2 - 1236*X^3) + G * (-1792*X - 1800*X^2) = 0 :=
    mul_left_cancel₀ (show (1 - 12*X + 52*X^2 - 92*X^3 + 36*X^4 + 56*X^5 - 28*X^6 - 8*X^7 + 4*X^8 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (4*X - 20*X^2 + 24*X^3 - 4*X^4)*h + (-14*X + 66*X^2 - 64*X^3 - 10*X^4 + 4*X^5)*d1 + (-3*X^2 + 18*X^3 - 24*X^4 - 6*X^5 + 6*X^6)*d2)
  have h := congrArg (coeff (m+2)) h
  rcases m with _|_|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
