import OMAReductions.R_OeisA69922_conjecture_R1_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 band (9, 159] at n = 84.
-/

namespace OMA.R_OeisA69922_conjecture_R1_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 9 < n → n ≤ 84 → n % 2 = 0 → ∃ k : ℕ, k ≤ n ^ 2 ∧ k % 2 = 1 ∧ (n ^ n + k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 84 < n → n ≤ 159 → n % 2 = 0 → ∃ k : ℕ, k ≤ n ^ 2 ∧ k % 2 = 1 ∧ (n ^ n + k).Prime

theorem main : H1 → H2 → OMA.R_OeisA69922_conjecture_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 84
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA69922_conjecture_R1_H2_R1_H1_R1_H1_R1_H1_R1
