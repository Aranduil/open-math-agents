import OMAReductions.R_OeisA117545_conjecture_R2_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at m = 450.
-/

namespace OMA.R_OeisA117545_conjecture_R2_H1_R1_H2_R1_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 450 → ∃ j : ℕ, 0 < j ∧ m ∣ j ∧ ((cyclotomic j ℤ).eval 2).natAbs.Prime

def H2 : Prop :=
  ∀ m : ℕ, 450 < m → m ≤ 600 → ∃ j : ℕ, 0 < j ∧ m ∣ j ∧ ((cyclotomic j ℤ).eval 2).natAbs.Prime

theorem main : H1 → H2 → OMA.R_OeisA117545_conjecture_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 450
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA117545_conjecture_R2_H1_R1_H2_R1_H1_R1
