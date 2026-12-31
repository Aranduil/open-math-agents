import OMAReductions.R_OeisA53000_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (400000300, 800000600] at x = 600000450.
-/

namespace OMA.R_OeisA53000_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ x : ℕ, 400000300 < x → x ≤ 600000450 → x < 132000000000000000000 →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + 1854

def H2 : Prop :=
  ∀ x : ℕ, 600000450 < x → x ≤ 800000600 → x < 132000000000000000000 →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + 1854

theorem main : H1 → H2 → OMA.R_OeisA53000_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 x hlo hhi
  by_cases h : x ≤ 600000450
  · exact h1 x hlo h
  · exact h2 x (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA53000_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
