import OMAReductions.R_OeisA17666_conjecture_R1_H2_R2_H2_R1_H2_R1

/-!
Refine H2 at b = 1200.
-/

namespace OMA.R_OeisA17666_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ b k : ℕ, 600 < b → b ≤ 1200 → 1 < b → Odd b → 3 ≤ k →
    (∀ p : ℕ, p.Prime → p ∣ b → p ∣ σ 1 (b / p ^ b.factorization p)) → σ 1 b ≠ k * b

def H2 : Prop :=
  ∀ b k : ℕ, 1200 < b → 1 < b → Odd b → 3 ≤ k →
    (∀ p : ℕ, p.Prime → p ∣ b → p ∣ σ 1 (b / p ^ b.factorization p)) → σ 1 b ≠ k * b

theorem main : H1 → H2 → OMA.R_OeisA17666_conjecture_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 b k hlo
  by_cases h : b ≤ 1200
  · exact h1 b k hlo h
  · exact h2 b k (Nat.lt_of_not_ge h)

end OMA.R_OeisA17666_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1
