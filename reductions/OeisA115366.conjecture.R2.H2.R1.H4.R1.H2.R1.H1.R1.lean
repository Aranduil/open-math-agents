import OMAReductions.R_OeisA115366_conjecture_R2_H2_R1_H4_R1_H2_R1

/-!
Bisect H1 band (300, 600] at k = 450.
-/

namespace OMA.R_OeisA115366_conjecture_R2_H2_R1_H4_R1_H2_R1_H1_R1

open OeisA115366

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 450 → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
    (k : ℤ) * |(OeisA115366.a m : ℤ) * Nat.primeCounting' (10 ^ n) -
      (OeisA115366.a n : ℤ) * Nat.primeCounting' (10 ^ m)| ≤
      (Nat.primeCounting' (10 ^ m) : ℤ) * Nat.primeCounting' (10 ^ n)

def H2 : Prop :=
  ∀ k : ℕ, 450 < k → k ≤ 600 → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
    (k : ℤ) * |(OeisA115366.a m : ℤ) * Nat.primeCounting' (10 ^ n) -
      (OeisA115366.a n : ℤ) * Nat.primeCounting' (10 ^ m)| ≤
      (Nat.primeCounting' (10 ^ m) : ℤ) * Nat.primeCounting' (10 ^ n)

theorem main : H1 → H2 → OMA.R_OeisA115366_conjecture_R2_H2_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 450
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA115366_conjecture_R2_H2_R1_H4_R1_H2_R1_H1_R1
