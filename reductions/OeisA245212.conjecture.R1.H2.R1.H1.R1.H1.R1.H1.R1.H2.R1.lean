import OMAReductions.R_OeisA245212_conjecture_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ k m : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → 1 ≤ k → Odd m → 1 < m →
    m.primeFactors.card ≤ (∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p+2)) →
    (¬ ∃ p b : ℕ, p.Prime ∧ Odd p ∧ p.Coprime b ∧ 2^k*m = p*b) →
    padicValNat 2 (∑ d ∈ m.divisors, d*d.divisors.card) + m.primeFactors.card =
      padicValNat 2 m.divisors.card + ∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p+2) →
    OeisA245212.a (2^k*m) ≠ (σ 1 (2^k*m) : ℤ)

def H2 : Prop :=
  ∀ k m : ℕ, 300 < k → k ≤ 300 → 1 ≤ k → Odd m → 1 < m →
    m.primeFactors.card ≤ (∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p+2)) →
    (¬ ∃ p b : ℕ, p.Prime ∧ Odd p ∧ p.Coprime b ∧ 2^k*m = p*b) →
    padicValNat 2 (∑ d ∈ m.divisors, d*d.divisors.card) + m.primeFactors.card =
      padicValNat 2 m.divisors.card + ∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p+2) →
    OeisA245212.a (2^k*m) ≠ (σ 1 (2^k*m) : ℤ)

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 k m hlo
  by_cases h : k ≤ 300
  · exact h1 k m hlo h
  · exact h2 k m (Nat.lt_of_not_ge h)

end OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
