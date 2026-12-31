import OMAReductions.R_OeisA53000_conjecture_R1_H2_R1_H2_R1

/-!
Refine H2 at x = 800000600.
-/

namespace OMA.R_OeisA53000_conjecture_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ x : ℕ, 400000300 < x → x ≤ 800000600 → x < 132000000000000000000 →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + 1854

def H2 : Prop :=
  ∀ x : ℕ, 800000600 < x → x < 132000000000000000000 →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + 1854

theorem main : H1 → H2 → OMA.R_OeisA53000_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 x hlo
  by_cases h : x ≤ 800000600
  · exact h1 x hlo h
  · exact h2 x (Nat.lt_of_not_ge h)

end OMA.R_OeisA53000_conjecture_R1_H2_R1_H2_R1_H2_R1
