import OMAReductions.R_oeis_a379725_R1_H2_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_oeis_a379725_R1_H2_R1_H2_R1

open ArithmeticFunction Finset
open scoped sigma

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 600 → (2 ^ (k + 1) - 1).Prime →
    (∃ m : ℕ, Odd m ∧ ∑ d ∈ m.divisors, d = 2 * m ∧ m ≤ 2 ^ k * (2 ^ (k + 1) - 1)) →
    ¬ (2 ^ (k + 1) - 1) ∣
      Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ 2 ^ k * (2 ^ (k + 1) - 1)}

/-! Euclid-Euler, copied from Mathlib Archive/Wiedijk100Theorems/PerfectNumbers.lean -/

def H2 : Prop :=
  ∀ k : ℕ, 600 < k → (2 ^ (k + 1) - 1).Prime →
    (∃ m : ℕ, Odd m ∧ ∑ d ∈ m.divisors, d = 2 * m ∧ m ≤ 2 ^ k * (2 ^ (k + 1) - 1)) →
    ¬ (2 ^ (k + 1) - 1) ∣
      Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ 2 ^ k * (2 ^ (k + 1) - 1)}

/-! Euclid-Euler, copied from Mathlib Archive/Wiedijk100Theorems/PerfectNumbers.lean -/

theorem main : H1 → H2 → OMA.R_oeis_a379725_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 600
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a379725_R1_H2_R1_H2_R1
