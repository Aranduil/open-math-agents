import OMAStatements.S_oeis_a113956

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a113956.main := by
  intro S c G hS _ hc hg n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hG : (2*X-14*X^2+16*X^3+30*X^4+8*X^5)*G =
      X-3*X^2-4*X^3 + (X-3*X^2-2*X^3)*S := by
    apply mul_left_cancel₀ (show (8 : ℚ⟦X⟧) ≠ 0 by rw [← map_ofNat C 8]; simp)
    grind
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at h1 h2
  have key : d⁄dX ℚ G*(1-10*X+27*X^2+5*X^3-57*X^4-42*X^5-8*X^6) +
      G*(-2+8*X+13*X^2-40*X^3-44*X^4-12*X^5) = 1-4*X-2*X^2-2*X^3 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (4-16*X : ℚ⟦X⟧) ≠ 0 from
        fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (pow_ne_zero 2 X_ne_zero))
    let Q : ℚ⟦X⟧ := X-3*X^2-2*X^3
    linear_combination 2*(1-4*X)*Q*h2 - 2*((1-4*X)*(1-6*X-6*X^2)-2*Q)*hG +
      Q^2*(S*h1-2*d⁄dX ℚ S*hS)
  have h := congrArg (coeff (m+5)) key
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
