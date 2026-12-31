import OMAStatements.S_oeis_a172066
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a172066.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k

  -- Clear the Catalan power and rationalize the denominator before differentiating.
  have aux : (2*X)^9 * (G * (3*S-1+4*X)) = 2*(1-S)^9 := by
    rw [h3, mul_left_comm, ← mul_pow, h2]
  have hD : (4-14*X-8*X^2)*X^9*G = (1-8*X+19*X^2-10*X^3-7*X^4+2*X^5)*S - (1-10*X+33*X^2-36*X^3-3*X^4+12*X^5) := by
    have num : (3*S+1-4*X)*(1-S)^9 = 512*((1-8*X+19*X^2-10*X^3-7*X^4+2*X^5)*S - (1-10*X+33*X^2-36*X^3-3*X^4+12*X^5)) := by
      clear * - h1
      grind only
    apply mul_left_cancel₀ (show (1024 : ℚ⟦X⟧) ≠ 0 from
        fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)
    linear_combination (3*S+1-4*X)*aux - 4608*X^9*G*h1 + 2*num
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (2*X - 23*X^2 + 90*X^3 - 121*X^4 - 20*X^5 + 93*X^6 + 14*X^7 - 8*X^8) + G * (18 - 194*X + 696*X^2 - 804*X^3 - 266*X^4 + 582*X^5 + 120*X^6 - 44*X^7) = 18 + 6*X := by
    apply mul_left_cancel₀ (mul_ne_zero (show (4-16*X : ℚ⟦X⟧) ≠ 0 from
        fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (pow_ne_zero 8 X_ne_zero))
    let Q : ℚ⟦X⟧ := 1-8*X+19*X^2-10*X^3-7*X^4+2*X^5
    let Q' : ℚ⟦X⟧ := -8+38*X-30*X^2-28*X^3+10*X^4
    linear_combination (2*(1-4*X)*Q*e2 - 2*((1-4*X)*Q'-2*Q)*hD + Q^2*(S*e1 - 2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  have d2 := congrArg (d⁄dX ℚ) d1
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1 d2
  have h : (d⁄dX ℚ) ((d⁄dX ℚ) (d⁄dX ℚ G)) * (2*X^3 - 7*X^4 - 4*X^5) + (d⁄dX ℚ) (d⁄dX ℚ G) * (34*X^2 - 136*X^3 - 90*X^4) + d⁄dX ℚ G * (120*X - 758*X^2 - 582*X^3) + G * (-1200*X - 1056*X^2) = 0 :=
    mul_left_cancel₀ (show (1 - 16*X + 102*X^2 - 324*X^3 + 507*X^4 - 264*X^5 - 198*X^6 + 216*X^7 + 9*X^8 - 28*X^9 + 4*X^10 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (-2*X + 14*X^2 - 30*X^3 + 20*X^4 - 2*X^5)*h + (6*X - 40*X^2 + 76*X^3 - 30*X^4 - 14*X^5 + 2*X^6)*d1 + (X^2 - 8*X^3 + 19*X^4 - 10*X^5 - 7*X^6 + 2*X^7)*d2)
  have h := congrArg (coeff (m+2)) h
  rcases m with _|_|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
