import OMAReductions.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ p k : ℕ, 600 < p → p ≤ 1200 → p.Prime → 21 ≤ k → k % 4 = 1 → ¬ 3 ∣ 2 * p + 1 → 3 ∣ k →
    28 ≤ (2 * p + 1).primeFactors.card → sigma 1 (2 * p + 1) ≠ p * k + 3

def H2 : Prop :=
  ∀ p k : ℕ, 1200 < p → p.Prime → 21 ≤ k → k % 4 = 1 → ¬ 3 ∣ 2 * p + 1 → 3 ∣ k →
    28 ≤ (2 * p + 1).primeFactors.card → sigma 1 (2 * p + 1) ≠ p * k + 3

theorem main : H1 → H2 → OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p k hlo
  by_cases h : p ≤ 1200
  · exact h1 p k hlo h
  · exact h2 p k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1
