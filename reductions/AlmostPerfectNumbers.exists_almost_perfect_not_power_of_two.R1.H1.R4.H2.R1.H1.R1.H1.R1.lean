import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4_H2_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4_H2_R1_H1_R1_H1_R1

open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ a k : ℕ, a ≤ 75 → 2 ≤ a → 3 ≤ k → Odd k →
    Nat.Coprime (2 ^ (a + 1) - 1) (k ^ 2) → 2 ^ (a + 1) ∣ (σ 1 (k ^ 2) - 1) →
    ¬ (1 + (2 ^ (a + 1) - 1) * σ 1 (k ^ 2) = 2 * (2 ^ a * k ^ 2))

def H2 : Prop :=
  ∀ a k : ℕ, 75 < a → a ≤ 150 → 2 ≤ a → 3 ≤ k → Odd k →
    Nat.Coprime (2 ^ (a + 1) - 1) (k ^ 2) → 2 ^ (a + 1) ∣ (σ 1 (k ^ 2) - 1) →
    ¬ (1 + (2 ^ (a + 1) - 1) * σ 1 (k ^ 2) = 2 * (2 ^ a * k ^ 2))

theorem main : H1 → H2 → OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4_H2_R1_H1_R1.H1 := by
  intro h1 h2 a k hhi
  by_cases h : a ≤ 75
  · exact h1 a k h
  · exact h2 a k (Nat.lt_of_not_ge h) hhi

end OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4_H2_R1_H1_R1_H1_R1
