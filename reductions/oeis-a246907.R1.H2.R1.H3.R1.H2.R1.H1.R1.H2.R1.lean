import OMAReductions.R_oeis_a246907_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_oeis_a246907_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

open ArithmeticFunction
open OMA.R_oeis_a246907_R1_H2_R1 (sum_le_sigma succ_le_sigma)
open ArithmeticFunction

def H1 : Prop :=
  ∀ k w : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → 1 ≤ k → Odd w → 1 < w → ¬ w.Prime → ¬ 3 ∣ w →
    sigma 1 (2 ^ k * w ^ 2) < 2 * (2 ^ k * w ^ 2) →
    sigma 1 (2 ^ k * w ^ 2 + sigma 1 (2 ^ k * w ^ 2)) ≠ 3 * (2 ^ k * w ^ 2)

def H2 : Prop :=
  ∀ k w : ℕ, 300 < k → k ≤ 300 → 1 ≤ k → Odd w → 1 < w → ¬ w.Prime → ¬ 3 ∣ w →
    sigma 1 (2 ^ k * w ^ 2) < 2 * (2 ^ k * w ^ 2) →
    sigma 1 (2 ^ k * w ^ 2 + sigma 1 (2 ^ k * w ^ 2)) ≠ 3 * (2 ^ k * w ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a246907_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k w hlo
  by_cases h : k ≤ 300
  · exact h1 k w hlo h
  · exact h2 k w (Nat.lt_of_not_ge h)

end OMA.R_oeis_a246907_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
