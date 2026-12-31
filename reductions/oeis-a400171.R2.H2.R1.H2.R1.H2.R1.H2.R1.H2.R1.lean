import OMAReductions.R_oeis_a400171_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1204.
-/

namespace OMA.R_oeis_a400171_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a400171 Finset

def H1 : Prop :=
  ∀ k : ℕ, 602 < k → k ≤ 1204 → (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →
    primorialLog k ∣ arithmeticDerivative k →
    Squarefree k → 6 ≤ k.primeFactors.card → Even k.primeFactors.card →
    ¬ 2 ∣ k → arithmeticDerivative k / primorialLog k = 1

def H2 : Prop :=
  ∀ k : ℕ, 1204 < k → (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →
    primorialLog k ∣ arithmeticDerivative k →
    Squarefree k → 6 ≤ k.primeFactors.card → Even k.primeFactors.card →
    ¬ 2 ∣ k → arithmeticDerivative k / primorialLog k = 1

theorem main : H1 → H2 → OMA.R_oeis_a400171_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1204
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a400171_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
