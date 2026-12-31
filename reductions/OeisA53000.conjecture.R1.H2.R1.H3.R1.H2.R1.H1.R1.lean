import OMAReductions.R_OeisA53000_conjecture_R1_H2_R1_H3_R1_H2_R1

/-!
Bisect H1 band (11489126293, 22978252586] at n = 17233689439.
-/

namespace OMA.R_OeisA53000_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 11489126293 < n → n ≤ 17233689439 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 17233689439 < n → n ≤ 22978252586 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem main : H1 → H2 → OMA.R_OeisA53000_conjecture_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 17233689439
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA53000_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1
