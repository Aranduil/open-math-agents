import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R2_H2_R1_H1_R1

/-!
Refine H2 at d = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R2_H2_R1_H1_R1_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ d k : ℕ, 150 < d → d ≤ 300 → d ≤ 300 → Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    ∃ D : ℕ, ∀ a : ℕ, max 5 k ≤ a → ∀ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) →
      ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ D) ∧
        ∀ p ∈ T, ∀ q : ℕ, q ∈ T → p % 5 = 3 → q % 5 = 3 →
            (∃ j : ℕ, p + 1 = 2 ^ (4 * j + 3) * q) → rank q < rank p

def H2 : Prop :=
  ∀ d k : ℕ, 300 < d → d ≤ 300 → Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    ∃ D : ℕ, ∀ a : ℕ, max 5 k ≤ a → ∀ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) →
      ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ D) ∧
        ∀ p ∈ T, ∀ q : ℕ, q ∈ T → p % 5 = 3 → q % 5 = 3 →
            (∃ j : ℕ, p + 1 = 2 ^ (4 * j + 3) * q) → rank q < rank p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 d k hlo
  by_cases h : d ≤ 300
  · exact h1 d k hlo h
  · exact h2 d k (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R2_H2_R1_H1_R1_H2_R1
