import OMAReductions.R_oeis_a379725_R1_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_oeis_a379725_R1_H2_R1_H1_R1

open ArithmeticFunction Finset
open scoped sigma

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → (2 ^ (k + 1) - 1).Prime →
    (∃ m : ℕ, Odd m ∧ ∑ d ∈ m.divisors, d = 2 * m ∧ m ≤ 2 ^ k * (2 ^ (k + 1) - 1)) →
    ¬ (2 ^ (k + 1) - 1) ∣
      Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ 2 ^ k * (2 ^ (k + 1) - 1)}

/-! Euclid-Euler, copied from Mathlib Archive/Wiedijk100Theorems/PerfectNumbers.lean -/

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → (2 ^ (k + 1) - 1).Prime →
    (∃ m : ℕ, Odd m ∧ ∑ d ∈ m.divisors, d = 2 * m ∧ m ≤ 2 ^ k * (2 ^ (k + 1) - 1)) →
    ¬ (2 ^ (k + 1) - 1) ∣
      Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ 2 ^ k * (2 ^ (k + 1) - 1)}

/-! Euclid-Euler, copied from Mathlib Archive/Wiedijk100Theorems/PerfectNumbers.lean -/

theorem main : H1 → H2 → OMA.R_oeis_a379725_R1_H2_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a379725_R1_H2_R1_H1_R1
