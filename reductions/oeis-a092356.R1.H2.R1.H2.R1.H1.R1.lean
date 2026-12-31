import OMAReductions.R_oeis_a092356_R1_H2_R1_H2_R1

/-!
Bisect H1 band (303, 606] at k = 454.
-/

namespace OMA.R_oeis_a092356_R1_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 454 → k % 2 = 1 →
    (∃ m : ℕ, 1 ≤ m ∧ m % 2 = 1 ∧ (∑ d ∈ m.divisors, d) = k * m) ∨
    (∃ a m : ℕ, 1 ≤ a ∧ 1 ≤ m ∧ m % 2 = 1 ∧
      (2 ^ a + 1) * (∑ d ∈ m.divisors, d) = k * 2 ^ a * m)

def H2 : Prop :=
  ∀ k : ℕ, 454 < k → k ≤ 606 → k % 2 = 1 →
    (∃ m : ℕ, 1 ≤ m ∧ m % 2 = 1 ∧ (∑ d ∈ m.divisors, d) = k * m) ∨
    (∃ a m : ℕ, 1 ≤ a ∧ 1 ≤ m ∧ m % 2 = 1 ∧
      (2 ^ a + 1) * (∑ d ∈ m.divisors, d) = k * 2 ^ a * m)

theorem main : H1 → H2 → OMA.R_oeis_a092356_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 454
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a092356_R1_H2_R1_H2_R1_H1_R1
