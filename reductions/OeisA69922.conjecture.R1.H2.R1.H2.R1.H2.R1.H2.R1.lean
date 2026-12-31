import OMAReductions.R_OeisA69922_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1236.
-/

namespace OMA.R_OeisA69922_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 618 < n → n ≤ 1236 → n % 2 = 1 → ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ^ 2 ∧ k % 2 = 0 ∧ (n ^ n + k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1236 < n → n % 2 = 1 → ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ^ 2 ∧ k % 2 = 0 ∧ (n ^ n + k).Prime

theorem main : H1 → H2 → OMA.R_OeisA69922_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1236
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA69922_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
