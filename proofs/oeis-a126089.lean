import OMAStatements.S_oeis_a126089

open PowerSeries OMA.S_oeis_a126089

theorem OMA.solution : type_of% @OMA.S_oeis_a126089.main := by
  intro F hF _ n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have u : (1 - 2*X : ℚ⟦X⟧) ≠ 0 := fun h => by simpa using congrArg constantCoeff h
  have hd := congrArg (d⁄dX ℚ) hF
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at hd
  have h : (1-2*X)*(1-4*X)*d⁄dX ℚ F = (-4+12*X)*F := by
    apply mul_left_cancel₀ (mul_ne_zero (show (2 : ℚ⟦X⟧) ≠ 0 by rw [← map_ofNat C 2]; simp) u)
    linear_combination F*hd - 2*d⁄dX ℚ F*hF
  have e := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, z] at e
  have h : d⁄dX ℚ (d⁄dX ℚ F) * (4*X^2-X) + d⁄dX ℚ F * (3-10*X) + F*12 = 0 := by
    apply mul_left_cancel₀ u
    linear_combination 3*h - X*e
  have h := congrArg (coeff m) h
  suffices (3-(m:ℚ))*(m+1)*coeff (m+1) F + 2*(2*(m:ℚ)-3)*(m-2)*coeff m F = 0 by
    simp [a, Nat.factorial_succ]
    linear_combination (m.factorial:ℚ)*this
  have d0 : constantCoeff (d⁄dX ℚ F) = coeff 1 F := by simpa using coeff_derivative F 0
  rcases m with _|_|m <;>
  simp [pow_succ, mul_sub, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, d0, ← map_ofNat C] at h ⊢ <;>
  linarith
