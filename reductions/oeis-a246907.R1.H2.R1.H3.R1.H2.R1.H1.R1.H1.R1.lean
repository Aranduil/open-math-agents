import OMAReductions.R_oeis_a246907_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_oeis_a246907_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1

open ArithmeticFunction
open OMA.R_oeis_a246907_R1_H2_R1 (sum_le_sigma succ_le_sigma)
open ArithmeticFunction

def H1 : Prop :=
  ∀ k w : ℕ, k ≤ 75 → 1 ≤ k → Odd w → 1 < w → ¬ w.Prime → ¬ 3 ∣ w →
    sigma 1 (2 ^ k * w ^ 2) < 2 * (2 ^ k * w ^ 2) →
    sigma 1 (2 ^ k * w ^ 2 + sigma 1 (2 ^ k * w ^ 2)) ≠ 3 * (2 ^ k * w ^ 2)

def H2 : Prop :=
  ∀ k w : ℕ, 75 < k → k ≤ 150 → 1 ≤ k → Odd w → 1 < w → ¬ w.Prime → ¬ 3 ∣ w →
    sigma 1 (2 ^ k * w ^ 2) < 2 * (2 ^ k * w ^ 2) →
    sigma 1 (2 ^ k * w ^ 2 + sigma 1 (2 ^ k * w ^ 2)) ≠ 3 * (2 ^ k * w ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a246907_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k w hhi
  by_cases h : k ≤ 75
  · exact h1 k w h
  · exact h2 k w (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a246907_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
