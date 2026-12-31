import OMAReductions.R_OeisA115366_conjecture_R2_H2_R1_H4_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_OeisA115366_conjecture_R2_H2_R1_H4_R1_H2_R1_H2_R1

open OeisA115366

def H1 : Prop :=
  ∀ k : ℕ, 600 < k → k ≤ 1200 → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
    (k : ℤ) * |(OeisA115366.a m : ℤ) * Nat.primeCounting' (10 ^ n) -
      (OeisA115366.a n : ℤ) * Nat.primeCounting' (10 ^ m)| ≤
      (Nat.primeCounting' (10 ^ m) : ℤ) * Nat.primeCounting' (10 ^ n)

def H2 : Prop :=
  ∀ k : ℕ, 1200 < k → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
    (k : ℤ) * |(OeisA115366.a m : ℤ) * Nat.primeCounting' (10 ^ n) -
      (OeisA115366.a n : ℤ) * Nat.primeCounting' (10 ^ m)| ≤
      (Nat.primeCounting' (10 ^ m) : ℤ) * Nat.primeCounting' (10 ^ n)

theorem main : H1 → H2 → OMA.R_OeisA115366_conjecture_R2_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1200
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_OeisA115366_conjecture_R2_H2_R1_H4_R1_H2_R1_H2_R1
