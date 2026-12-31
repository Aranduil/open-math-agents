import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1

/-!
Refine H2 at d = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ d k : ℕ, 150 < d → d ≤ 300 → d ≤ 300 → Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    2 ≤ d.primeFactors.card →
    ∃ M : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
      5 ≤ a → (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      2 ^ k * (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) =
        2 ^ (a + 1) * d * (∏ p ∈ T, p) →
      ((2 ^ a + 1).primeFactors.filter (fun p => orderOf (2 : ZMod p) = 2 * a)).card ≤ M

def H2 : Prop :=
  ∀ d k : ℕ, 300 < d → d ≤ 300 → Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    2 ≤ d.primeFactors.card →
    ∃ M : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
      5 ≤ a → (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      2 ^ k * (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) =
        2 ^ (a + 1) * d * (∏ p ∈ T, p) →
      ((2 ^ a + 1).primeFactors.filter (fun p => orderOf (2 : ZMod p) = 2 * a)).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 d k hlo
  by_cases h : d ≤ 300
  · exact h1 d k hlo h
  · exact h2 d k (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1
