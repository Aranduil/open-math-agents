import OMAReductions.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2_H2_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 75 → 11 ≤ a → Odd b → b.primeFactors.card = 3 →
    (∀ p ∈ b.primeFactors, 2 ^ (a + 1) < p) →
    1 + (2 ^ (a + 1) - 1) * σ 1 (b ^ 2) ≠ 2 ^ (a + 1) * b ^ 2

def H2 : Prop :=
  ∀ a b : ℕ, 75 < a → a ≤ 150 → 11 ≤ a → Odd b → b.primeFactors.card = 3 →
    (∀ p ∈ b.primeFactors, 2 ^ (a + 1) < p) →
    1 + (2 ^ (a + 1) - 1) * σ 1 (b ^ 2) ≠ 2 ^ (a + 1) * b ^ 2

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 a b hhi
  by_cases h : a ≤ 75
  · exact h1 a b h
  · exact h2 a b (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1
