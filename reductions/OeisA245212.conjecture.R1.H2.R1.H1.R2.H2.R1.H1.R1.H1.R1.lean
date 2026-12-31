import OMAReductions.R_OeisA245212_conjecture_R1_H2_R1_H1_R2_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ k m : ℕ, k ≤ 75 → 1 ≤ k → Odd m → 1 < m → 3 ≤ m.primeFactors.card →
    m.primeFactors.card ≤ (∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p+2)) →
    (¬ ∃ p b : ℕ, p.Prime ∧ Odd p ∧ p.Coprime b ∧ 2^k*m = p*b) →
    OeisA245212.a (2^k*m) ≠ (σ 1 (2^k*m) : ℤ)

def H2 : Prop :=
  ∀ k m : ℕ, 75 < k → k ≤ 150 → 1 ≤ k → Odd m → 1 < m → 3 ≤ m.primeFactors.card →
    m.primeFactors.card ≤ (∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p+2)) →
    (¬ ∃ p b : ℕ, p.Prime ∧ Odd p ∧ p.Coprime b ∧ 2^k*m = p*b) →
    OeisA245212.a (2^k*m) ≠ (σ 1 (2^k*m) : ℤ)

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 k m hhi
  by_cases h : k ≤ 75
  · exact h1 k m h
  · exact h2 k m (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1
