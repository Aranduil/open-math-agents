import OMAReductions.R_OeisA117545_conjecture_R2_H2_R1_H2_R1

/-!
Refine H2 at b = 1208.
-/

namespace OMA.R_OeisA117545_conjecture_R2_H2_R1_H2_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ b : ℕ, 604 < b → b ≤ 1208 → (∀ a e : ℕ, 1 < a → 1 < e → b ≠ a^e) →
    ∀ m : ℕ, 0 < m →
      ∃ j : ℕ, 0 < j ∧ m ∣ j ∧ ((cyclotomic j ℤ).eval (b : ℤ)).natAbs.Prime

def H2 : Prop :=
  ∀ b : ℕ, 1208 < b → (∀ a e : ℕ, 1 < a → 1 < e → b ≠ a^e) →
    ∀ m : ℕ, 0 < m →
      ∃ j : ℕ, 0 < j ∧ m ∣ j ∧ ((cyclotomic j ℤ).eval (b : ℤ)).natAbs.Prime

theorem main : H1 → H2 → OMA.R_OeisA117545_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 b hlo
  by_cases h : b ≤ 1208
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_OeisA117545_conjecture_R2_H2_R1_H2_R1_H2_R1
