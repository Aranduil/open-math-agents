import OMAReductions.R_Green66_green_66_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 602.
-/

namespace OMA.R_Green66_green_66_R1_H2_R1_H2_R1_H2_R1

open Filter Set

def H1 : Prop :=
  ∀ k : ℕ, 301 < k → k ≤ 602 → (∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧ n ≤ M ∧ (M - n) ^ 4 ≤ k ^ 4 * M) →
    ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧ n ≤ M ∧ 10000 * (M + 1 - n) ^ 4 ≤ M

def H2 : Prop :=
  ∀ k : ℕ, 602 < k → (∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧ n ≤ M ∧ (M - n) ^ 4 ≤ k ^ 4 * M) →
    ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧ n ≤ M ∧ 10000 * (M + 1 - n) ^ 4 ≤ M

theorem main : H1 → H2 → OMA.R_Green66_green_66_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 602
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Green66_green_66_R1_H2_R1_H2_R1_H2_R1
