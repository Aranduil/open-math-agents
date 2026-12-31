import OMAReductions.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2_H2_R1_H2_R1

/-!
Refine H2 at a = 1200.
-/

namespace OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ a b : ℕ, 600 < a → a ≤ 1200 → 11 ≤ a → Odd b → b.primeFactors.card = 3 →
    (∀ p ∈ b.primeFactors, 2 ^ (a + 1) < p) →
    1 + (2 ^ (a + 1) - 1) * σ 1 (b ^ 2) ≠ 2 ^ (a + 1) * b ^ 2

def H2 : Prop :=
  ∀ a b : ℕ, 1200 < a → 11 ≤ a → Odd b → b.primeFactors.card = 3 →
    (∀ p ∈ b.primeFactors, 2 ^ (a + 1) < p) →
    1 + (2 ^ (a + 1) - 1) * σ 1 (b ^ 2) ≠ 2 ^ (a + 1) * b ^ 2

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 a b hlo
  by_cases h : a ≤ 1200
  · exact h1 a b hlo h
  · exact h2 a b (Nat.lt_of_not_ge h)

end OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
