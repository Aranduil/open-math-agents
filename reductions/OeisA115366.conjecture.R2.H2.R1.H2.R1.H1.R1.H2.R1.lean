import OMAReductions.R_OeisA115366_conjecture_R2_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_OeisA115366_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R1

open OeisA115366

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, 100 * OeisA115366.a n ≤ 178 * Nat.primeCounting' (10 ^ n)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 300 → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, 100 * OeisA115366.a n ≤ 178 * Nat.primeCounting' (10 ^ n)

theorem main : H1 → H2 → OMA.R_OeisA115366_conjecture_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 300
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_OeisA115366_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R1
