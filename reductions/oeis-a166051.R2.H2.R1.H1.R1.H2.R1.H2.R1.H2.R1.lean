import OMAReductions.R_oeis_a166051_R2_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 4001200.
-/

namespace OMA.R_oeis_a166051_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 2000600 < k → k ≤ 4001200 → Squarefree k →
    k % 840 ∈ ([37, 253, 277, 373, 613, 757] : List ℕ) →
    jacobiSym 11 k ≠ -1 →
    jacobiSym 11 k + jacobiSym 17 k ≤ 1 →
    jacobiSym 11 k + jacobiSym 17 k + jacobiSym 23 k ≤ 1 →
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ k / 4 ∧ ∑ i ∈ Icc 1 u, jacobiSym (i : ℤ) k < 0

def H2 : Prop :=
  ∀ k : ℕ, 4001200 < k → Squarefree k →
    k % 840 ∈ ([37, 253, 277, 373, 613, 757] : List ℕ) →
    jacobiSym 11 k ≠ -1 →
    jacobiSym 11 k + jacobiSym 17 k ≤ 1 →
    jacobiSym 11 k + jacobiSym 17 k + jacobiSym 23 k ≤ 1 →
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ k / 4 ∧ ∑ i ∈ Icc 1 u, jacobiSym (i : ℤ) k < 0

theorem main : H1 → H2 → OMA.R_oeis_a166051_R2_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 4001200
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a166051_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
