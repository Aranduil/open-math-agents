import OMAStatements.S_oeis_a165203
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a165203.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k

  have hD : (2*X-8*X^2-2*X^3)*G = (1-X^2)*S - (1-4*X-5*X^2) := by
    apply mul_left_cancel₀ (mul_ne_zero (show (32 : ℚ⟦X⟧) ≠ 0 by rw [← map_ofNat C 32]; simp) (pow_ne_zero 3 X_ne_zero))
    grind
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-X + 8*X^2 - 14*X^3 - 12*X^4 + 15*X^5 + 4*X^6) + G * (-1 + 10*X - 22*X^2 - 4*X^3 - 9*X^4 + 2*X^5) = -1 + 8*X^2 + 12*X^3 + 5*X^4 := by
    apply mul_left_cancel₀ (show (4 : ℚ⟦X⟧) ≠ 0 from
        fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)
    linear_combination -(2*(1-4*X)*(1-X^2)*e2 - 2*((1-4*X)*(-2*X)-2*(1-X^2))*hD +
      (1-X^2)^2*(S*e1 - 2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1
  have h : (d⁄dX ℚ) (d⁄dX ℚ G) * (5*X^2 + 5*X^3 - 285*X^4 + 695*X^5 + 180*X^6) + d⁄dX ℚ G * (-21*X + 89*X^2 - 353*X^3 + 1191*X^4 + 694*X^5) + G * (-31 + 141*X + 247*X^2 - 561*X^3 + 212*X^4) = -31 - 119*X + 137*X^2 + 305*X^3 :=
    mul_left_cancel₀ (show (-1 + X^2 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (-31 - 119*X)*h + (5*X + 45*X^2)*d1)
  have h := congrArg (coeff (m+4)) h
  rcases m with _|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
