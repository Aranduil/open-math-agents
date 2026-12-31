import OMAReductions.R_oeis_a166051_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1860.
-/

namespace OMA.R_oeis_a166051_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 930 < k → k ≤ 1860 → k % 24 = 21 → Squarefree k →
    0 ≤ jacobiSym 7 k →
    0 ≤ jacobiSym 5 k + jacobiSym 7 k →
    0 ≤ jacobiSym 7 k + jacobiSym 11 k →
    0 ≤ jacobiSym 11 k + jacobiSym 13 k →
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ (k - 1) / 2 ∧ ∑ i ∈ Finset.Icc 1 u, jacobiSym (i : ℤ) k < 0

def H2 : Prop :=
  ∀ k : ℕ, 1860 < k → k % 24 = 21 → Squarefree k →
    0 ≤ jacobiSym 7 k →
    0 ≤ jacobiSym 5 k + jacobiSym 7 k →
    0 ≤ jacobiSym 7 k + jacobiSym 11 k →
    0 ≤ jacobiSym 11 k + jacobiSym 13 k →
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ (k - 1) / 2 ∧ ∑ i ∈ Finset.Icc 1 u, jacobiSym (i : ℤ) k < 0

theorem main : H1 → H2 → OMA.R_oeis_a166051_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1860
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a166051_R1_H2_R1_H2_R1_H2_R1_H2_R1
