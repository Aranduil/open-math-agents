import OMAReductions.R_oeis_a082449_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_oeis_a082449_R1_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a082449

def H1 : Prop :=
  ∀ n p : ℕ, n ≤ 75 → p.Prime → treeDepth p = n →
    (∀ q : ℕ, q.Prime → treeDepth q = n → p ≤ q) → n ≤ iterSteps p

def H2 : Prop :=
  ∀ n p : ℕ, 75 < n → n ≤ 150 → p.Prime → treeDepth p = n →
    (∀ q : ℕ, q.Prime → treeDepth q = n → p ≤ q) → n ≤ iterSteps p

theorem main : H1 → H2 → OMA.R_oeis_a082449_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n p hhi
  by_cases h : n ≤ 75
  · exact h1 n p h
  · exact h2 n p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a082449_R1_H2_R1_H2_R1_H1_R1_H1_R1
