import OMAReductions.R_OeisA53000_conjecture_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 45956505172.
-/

namespace OMA.R_OeisA53000_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 22978252586 < n → n ≤ 45956505172 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 45956505172 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem main : H1 → H2 → OMA.R_OeisA53000_conjecture_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 45956505172
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA53000_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1
