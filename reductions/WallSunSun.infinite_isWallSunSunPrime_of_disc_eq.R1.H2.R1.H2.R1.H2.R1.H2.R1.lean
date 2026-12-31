import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1_H2_R1_H2_R1

-- Reduction WallSunSun.infinite_isWallSunSunPrime_of_disc_eq.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step WallSunSun.infinite_isWallSunSunPrime_of_disc_eq.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1_H2_R1_H2_R1_H2_R1

open NumberField Polynomial
open QuadraticAlgebra in
open QuadraticAlgebra in
open QuadraticAlgebra in

/-- First half. -/
def H1 : Prop :=
  ∀ (d : ℤ), d < 0 → ¬ (d < 0) → 0 < d → 2 ≤ d → Squarefree d → ¬ d ≡ 1 [ZMOD 4] →
    ∀ a b : ℤ, a^2 - d*b^2 = 1 → b ≠ 0 → ∀ B : ℕ, ∃ k p : ℕ,
    B < p ∧ k+1 < p ∧ p.Prime ∧ (p : ℤ)^2 ∣ (Chebyshev.S ℤ (k : ℤ)).eval (2*a)

/-- Second half. -/
def H2 : Prop :=
  ∀ (d : ℤ), ¬ (d < 0) → ¬ (d < 0) → 0 < d → 2 ≤ d → Squarefree d → ¬ d ≡ 1 [ZMOD 4] →
    ∀ a b : ℤ, a^2 - d*b^2 = 1 → b ≠ 0 → ∀ B : ℕ, ∃ k p : ℕ,
    B < p ∧ k+1 < p ∧ p.Prime ∧ (p : ℤ)^2 ∣ (Chebyshev.S ℤ (k : ℤ)).eval (2*a)

theorem main : H1 → H2 →
    OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d < 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1_H2_R1_H2_R1_H2_R1
