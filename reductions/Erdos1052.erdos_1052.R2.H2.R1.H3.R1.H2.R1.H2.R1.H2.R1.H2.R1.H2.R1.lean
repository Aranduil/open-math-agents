import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at d = 1200.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators Classical
open ArithmeticFunction

def H1 : Prop :=
  ∀ d k : ℕ, 600 < d → d ≤ 1200 → Odd d → 1 < d → ¬ 3 ∣ d → d < 2 ^ k → 2 ^ k < 2 * d →
    2 ≤ d.primeFactors.card →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
      max 5 k ≤ a → a % 6 ≠ 3 →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) →
      (T.filter (fun p => ordCompl[2] (1 + p) ∈ T ∧ 32 ∣ 1 + p)).card ≤ B

def H2 : Prop :=
  ∀ d k : ℕ, 1200 < d → Odd d → 1 < d → ¬ 3 ∣ d → d < 2 ^ k → 2 ^ k < 2 * d →
    2 ≤ d.primeFactors.card →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
      max 5 k ≤ a → a % 6 ≠ 3 →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) →
      (T.filter (fun p => ordCompl[2] (1 + p) ∈ T ∧ 32 ∣ 1 + p)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d k hlo
  by_cases h : d ≤ 1200
  · exact h1 d k hlo h
  · exact h2 d k (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
