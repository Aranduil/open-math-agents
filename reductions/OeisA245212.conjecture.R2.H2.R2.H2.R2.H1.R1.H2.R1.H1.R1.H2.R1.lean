import OMAReductions.R_OeisA245212_conjecture_R2_H2_R2_H2_R2_H1_R1_H2_R1_H1_R1

/-!
Refine H2 at m = 300.
-/

namespace OMA.R_OeisA245212_conjecture_R2_H2_R2_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → m ≤ 300 → Odd m → 1 < m → ¬ m.Prime → ¬ IsSquare m → ¬ Squarefree m →
    (∃ p ∈ m.primeFactors, m.factorization p % 4 = 2 ∨ m.factorization p % 4 = 3) →
    2 ≤ m.primeFactors.card →
    (∀ p ∈ m.primeFactors,
      p ∣ (∑ d ∈ (m / p ^ m.factorization p).divisors, d * d.divisors.card) +
        σ 1 (m / p ^ m.factorization p)) →
    (∑ d ∈ m.divisors, d * d.divisors.card) + σ 1 m ≠ 2 * (m * σ 0 m)

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 300 → Odd m → 1 < m → ¬ m.Prime → ¬ IsSquare m → ¬ Squarefree m →
    (∃ p ∈ m.primeFactors, m.factorization p % 4 = 2 ∨ m.factorization p % 4 = 3) →
    2 ≤ m.primeFactors.card →
    (∀ p ∈ m.primeFactors,
      p ∣ (∑ d ∈ (m / p ^ m.factorization p).divisors, d * d.divisors.card) +
        σ 1 (m / p ^ m.factorization p)) →
    (∑ d ∈ m.divisors, d * d.divisors.card) + σ 1 m ≠ 2 * (m * σ 0 m)

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R2_H2_R2_H2_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 300
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA245212_conjecture_R2_H2_R2_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1
