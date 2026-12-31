import OMAReductions.R_OeisA117545_conjecture_R2_H1_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_OeisA117545_conjecture_R2_H1_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 600 → ∃ j : ℕ, 0 < j ∧ m ∣ j ∧ ((cyclotomic j ℤ).eval 2).natAbs.Prime

def H2 : Prop :=
  ∀ m : ℕ, 600 < m → ∃ j : ℕ, 0 < j ∧ m ∣ j ∧ ((cyclotomic j ℤ).eval 2).natAbs.Prime

theorem main : H1 → H2 → OMA.R_OeisA117545_conjecture_R2_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 600
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA117545_conjecture_R2_H1_R1_H2_R1
