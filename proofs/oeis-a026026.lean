import OMAStatements.S_oeis_a026026
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a026026.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hD : 2*X^3*G = 1 - 7*X + 15*X^2 - 10*X^3 + (-1 + 5*X - 7*X^2 + 2*X^3)*S := by
    apply mul_left_cancel₀ (show (64 : ℚ⟦X⟧) ≠ 0 by simp [← map_ofNat C])
    calc
      _ = (2*X*c)^7 + 16*X^2*(2*X*c)^3 := by rw [h3]; ring
      _ = _ := by rw [h2]; clear h2 h3; grind
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, ← map_ofNat C] at e1 e2
  simp only [map_ofNat] at e1 e2
  have h : d⁄dX ℚ G * (X - 9*X^2 + 27*X^3 - 30*X^4 + 8*X^5) +
      G * (3 - 20*X + 37*X^2 - 14*X^3 - 4*X^4) = 5*X^2 - 20*X^3 + 20*X^4 := by
    apply mul_left_cancel₀ (show (-4*X^2 : ℚ⟦X⟧) ≠ 0 by simp [← map_ofNat C])
    linear_combination (-2 + 18*X - 54*X^2 + 60*X^3 - 16*X^4)*e2 +
      (-14 + 88*X - 152*X^2 + 56*X^3)*hD +
      (1 - 10*X + 39*X^2 - 74*X^3 + 69*X^4 - 28*X^5 + 4*X^6)*(S*e1 - 2*d⁄dX ℚ S*h1)
  have d1 := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, ← map_ofNat C] at d1
  simp only [map_ofNat] at d1
  have h : (d⁄dX ℚ) (d⁄dX ℚ G) * (-11*X^2 + 70*X^3 - 104*X^4) +
      d⁄dX ℚ G * (-6*X + 38*X^2 - 20*X^3) +
      G * (114 - 306*X - 16*X^2) = 80*X^2 :=
    mul_left_cancel₀ (show (-1 + 5*X - 7*X^2 + 2*X^3 : ℚ⟦X⟧) ≠ 0 from
      fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h)
      (by linear_combination (-38 + 112*X)*h + (11*X - 26*X^2)*d1)
  have h := congrArg (coeff (m+3)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
