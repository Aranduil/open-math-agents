import OMAReductions.R_OeisA115366_conjecture_R2_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 band (0, 150] at k = 75.
-/

namespace OMA.R_OeisA115366_conjecture_R2_H2_R1_H2_R1_H1_R1_H1_R1

open OeisA115366

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 75 → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, 100 * OeisA115366.a n ≤ 178 * Nat.primeCounting' (10 ^ n)

def H2 : Prop :=
  ∀ k : ℕ, 75 < k → k ≤ 150 → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, 100 * OeisA115366.a n ≤ 178 * Nat.primeCounting' (10 ^ n)

theorem main : H1 → H2 → OMA.R_OeisA115366_conjecture_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 75
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA115366_conjecture_R2_H2_R1_H2_R1_H1_R1_H1_R1
