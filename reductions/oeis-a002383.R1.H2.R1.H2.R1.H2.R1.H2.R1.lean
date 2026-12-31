import OMAReductions.R_oeis_a002383_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a002383_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators
open OMA.R_oeis_a002383_R1

def H1 : Prop :=
  ∀ p b c q : ℕ, 600 < p → p ≤ 1200 → Nat.Prime p → 1000000000000000 ≤ p → 2 ≤ b → 3 ≤ c → b < c →
    Nat.Prime q → 11 ≤ q → (∑ i ∈ Finset.range q, b ^ i) = p →
    p * (c + 1) = c ^ 7 + 1 → p % (14 * q) = 1 → b ^ (q - 1) < c ^ 6 →
    ∃ k : ℕ, p = k ^ 2 + k + 1

def H2 : Prop :=
  ∀ p b c q : ℕ, 1200 < p → Nat.Prime p → 1000000000000000 ≤ p → 2 ≤ b → 3 ≤ c → b < c →
    Nat.Prime q → 11 ≤ q → (∑ i ∈ Finset.range q, b ^ i) = p →
    p * (c + 1) = c ^ 7 + 1 → p % (14 * q) = 1 → b ^ (q - 1) < c ^ 6 →
    ∃ k : ℕ, p = k ^ 2 + k + 1

theorem main : H1 → H2 → OMA.R_oeis_a002383_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p b c q hlo
  by_cases h : p ≤ 1200
  · exact h1 p b c q hlo h
  · exact h2 p b c q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002383_R1_H2_R1_H2_R1_H2_R1_H2_R1
