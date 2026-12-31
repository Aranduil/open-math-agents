import OMAReductions.R_OeisA53000_conjecture_R1_H2_R2_H3_R1_H2_R1

/-!
Bisect H1 band (11489125593, 22978251186] at n = 17233688389.
-/

namespace OMA.R_OeisA53000_conjecture_R1_H2_R2_H3_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 11489125593 < n → n ≤ 17233688389 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 17233688389 < n → n ≤ 22978251186 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem main : H1 → H2 → OMA.R_OeisA53000_conjecture_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 17233688389
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA53000_conjecture_R1_H2_R2_H3_R1_H2_R1_H1_R1
