import OMAReductions.R_OeisA115366_conjecture_R2_H2_R1_H4_R1

/-!
Bisect H1 band (0, 300] at k = 150.
-/

namespace OMA.R_OeisA115366_conjecture_R2_H2_R1_H4_R1_H1_R1

open OeisA115366

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 150 → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
    (k : ℤ) * |(OeisA115366.a m : ℤ) * Nat.primeCounting' (10 ^ n) -
      (OeisA115366.a n : ℤ) * Nat.primeCounting' (10 ^ m)| ≤
      (Nat.primeCounting' (10 ^ m) : ℤ) * Nat.primeCounting' (10 ^ n)

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
    (k : ℤ) * |(OeisA115366.a m : ℤ) * Nat.primeCounting' (10 ^ n) -
      (OeisA115366.a n : ℤ) * Nat.primeCounting' (10 ^ m)| ≤
      (Nat.primeCounting' (10 ^ m) : ℤ) * Nat.primeCounting' (10 ^ n)

theorem main : H1 → H2 → OMA.R_OeisA115366_conjecture_R2_H2_R1_H4_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 150
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA115366_conjecture_R2_H2_R1_H4_R1_H1_R1
