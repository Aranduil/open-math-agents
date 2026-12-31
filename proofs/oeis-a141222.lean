import OMAStatements.S_oeis_a141222
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a141222.main := by
  intro S G h1 h0 h2 n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) h2
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X - 6*X^2 + 8*X^3) + G * (1 - 8*X + 4*X^2) = 1 + 2*X := by
    apply mul_left_cancel₀ (mul_ne_zero (show (4 : ℚ⟦X⟧) ≠ 0 from
        fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)
      (show S ≠ 0 from fun h => by simp [h] at h0))
    linear_combination 2*(1-2*X)*e2 + 8*h2 - (1-2*X)*(1+2*X*G)*(S*e1 - 2*d⁄dX ℚ S*h1)
  have h := congrArg (coeff (m+2)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
