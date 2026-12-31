import OMAReductions.R_Green66_green_66_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (301, 602] at k = 451.
-/

namespace OMA.R_Green66_green_66_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Filter Set

def H1 : Prop :=
  ∀ k : ℕ, 301 < k → k ≤ 451 → (∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧ n ≤ M ∧ (M - n) ^ 4 ≤ k ^ 4 * M) →
    ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧ n ≤ M ∧ 10000 * (M + 1 - n) ^ 4 ≤ M

def H2 : Prop :=
  ∀ k : ℕ, 451 < k → k ≤ 602 → (∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧ n ≤ M ∧ (M - n) ^ 4 ≤ k ^ 4 * M) →
    ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧ n ≤ M ∧ 10000 * (M + 1 - n) ^ 4 ≤ M

theorem main : H1 → H2 → OMA.R_Green66_green_66_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 451
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Green66_green_66_R1_H2_R1_H2_R1_H2_R1_H1_R1
