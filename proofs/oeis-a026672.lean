import OMAStatements.S_oeis_a026672
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a026672.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hD : (-2*X + 8*X^2 + 2*X^3)*G = 1 - 5*X + 2*X^2 + (-1 + 3*X)*S := by
    apply mul_left_cancel₀ (show (128 * X^5 : ℚ⟦X⟧) ≠ 0 by simp [← map_ofNat C])
    grind
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, ← map_ofNat C] at e1 e2
  simp only [map_ofNat] at e1 e2
  have h : d⁄dX ℚ G * (-X + 11*X^2 - 39*X^3 + 41*X^4 + 12*X^5) +
      G * (-1 + 10*X - 27*X^2 + 8*X^3 + 18*X^4) = -2*X + 6*X^2 + 6*X^3 := by
    apply mul_left_cancel₀ (show (-4 : ℚ⟦X⟧) ≠ 0 by simp [← map_ofNat C])
    linear_combination (-2 + 14*X - 24*X^2)*e2 + (-10 + 36*X)*hD +
      (1 - 6*X + 9*X^2)*(S*e1 - 2*d⁄dX ℚ S*h1)
  have d1 := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, ← map_ofNat C] at d1
  simp only [map_ofNat] at d1
  have h : d⁄dX ℚ (d⁄dX ℚ G) * (-X^2 + 8*X^3 - 15*X^4 - 4*X^5) +
      d⁄dX ℚ G * (4*X - 22*X^2 + 24*X^3 - 2*X^4) +
      G * (6 - 32*X + 12*X^2 + 12*X^3) = 10*X + 6*X^2 :=
    mul_left_cancel₀ (show (3*X-1 : ℚ⟦X⟧) ≠ 0 from
      fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h)
      (by linear_combination 6*h - X*d1)
  have h := congrArg (coeff (m+3)) h
  rcases m with _|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
