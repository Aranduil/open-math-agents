import OMAStatements.S_oeis_a174783
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a174783.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have e := congrArg (d⁄dX ℚ) h1
  have f := congrArg (d⁄dX ℚ) h2
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e f
  have h : d⁄dX ℚ G * (X - 5*X^3 + 4*X^5) + G * (-2*X - 2*X^2 + 2*X^3 + 8*X^4) = X := by
    apply mul_left_cancel₀ (show (4*(1+2*X) : ℚ⟦X⟧) ≠ 0 from
        fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)
    linear_combination
      X * ((1+2*X)*(2*S*f - (1+2*(1-X^2)*G)*e -
          2*(2*(1-X^2)*d⁄dX ℚ G - 4*X*G)*h1) +
          4*((1+2*(1-X^2)*G)*h1 - S*h2))
  have h := congrArg (coeff (m+4)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
