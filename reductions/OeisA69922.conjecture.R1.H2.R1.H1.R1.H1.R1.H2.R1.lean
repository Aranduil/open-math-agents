import OMAReductions.R_OeisA69922_conjecture_R1_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at n = 318.
-/

namespace OMA.R_OeisA69922_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 159 < n → n ≤ 318 → n ≤ 309 → n % 2 = 0 → ∃ k : ℕ, k ≤ n ^ 2 ∧ k % 2 = 1 ∧ (n ^ n + k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 318 < n → n ≤ 309 → n % 2 = 0 → ∃ k : ℕ, k ≤ n ^ 2 ∧ k % 2 = 1 ∧ (n ^ n + k).Prime

theorem main : H1 → H2 → OMA.R_OeisA69922_conjecture_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 318
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA69922_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1
