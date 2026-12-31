import OMAReductions.R_oeis_a092356_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1212.
-/

namespace OMA.R_oeis_a092356_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 606 < k → k ≤ 1212 → k % 2 = 1 →
    (∃ m : ℕ, 1 ≤ m ∧ m % 2 = 1 ∧ (∑ d ∈ m.divisors, d) = k * m) ∨
    (∃ a m : ℕ, 1 ≤ a ∧ 1 ≤ m ∧ m % 2 = 1 ∧
      (2 ^ a + 1) * (∑ d ∈ m.divisors, d) = k * 2 ^ a * m)

def H2 : Prop :=
  ∀ k : ℕ, 1212 < k → k % 2 = 1 →
    (∃ m : ℕ, 1 ≤ m ∧ m % 2 = 1 ∧ (∑ d ∈ m.divisors, d) = k * m) ∨
    (∃ a m : ℕ, 1 ≤ a ∧ 1 ≤ m ∧ m % 2 = 1 ∧
      (2 ^ a + 1) * (∑ d ∈ m.divisors, d) = k * 2 ^ a * m)

theorem main : H1 → H2 → OMA.R_oeis_a092356_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1212
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a092356_R1_H2_R1_H2_R1_H2_R1
