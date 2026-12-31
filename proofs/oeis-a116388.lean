import OMAStatements.S_oeis_a116388
open PowerSeries
lemma implicit_deriv {S T V : ℚ⟦X⟧} (q : T = V*S) :
    2*S^2*V*d⁄dX ℚ T = (2*S^2*d⁄dX ℚ V + V*d⁄dX ℚ (S^2))*T := by
  rw [q];simp;ring

theorem OMA.solution : type_of% @OMA.S_oeis_a116388.main := by
  intro S M G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (4*X^3-16*X^4-8*X^5+44*X^6+44*X^7+12*X^8)*G - (2*X^3-4*X^4-6*X^5) = (2*X^3-6*X^4-4*X^5)*S := by
    linear_combination (2*X^3 - 4*X^4 - 6*X^5 + (2*X^3 - 6*X^4 - 4*X^5)*S)*h3 + ((X^2 - 2*X^3 - 3*X^4)*S*G + (X^2 - 3*X^3 - 2*X^4)*S^2*G)*h2 + ((-4*X^3 + 8*X^4 + 12*X^5 + 4*X^6)*G + (-X^2 + 3*X^3 + 2*X^4)*S*G)*h1
  have L := implicit_deriv hD
  simp [h1,z] at L
  have h : d⁄dX ℚ G * (-1 + 7*X - 8*X^2 - 25*X^3 + 18*X^4 + 52*X^5 + 31*X^6 + 6*X^7) + G * (2*X - 17*X^2 + 7*X^3 + 61*X^4 + 51*X^5 + 12*X^6) = -1 + X + 3*X^2 + 3*X^3 :=
    mul_left_cancel₀ (show (X^6*(-16 + 32*X + 48*X^2) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (ne_of_apply_ne constantCoeff (by simp [←map_ofNat C]))) (by linear_combination L)
  have h := congrArg (coeff (m+6)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ←map_ofNat C] at h ⊢ <;>
  linarith
