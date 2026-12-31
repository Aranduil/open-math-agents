import OMAReductions.R_arxiv_1810_06660_R1_H2_R2_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_arxiv_1810_06660_R1_H2_R2_H1_R1_H1_R1

open Finset SimpleGraph
open scoped BigOperators
open SimpleGraph Finset
open Finset SimpleGraph
open SimpleGraph
open scoped BigOperators
open SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ n k l m : ℕ, n ≤ 150 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsSRGWith n k l m → 4 ≤ k → k < n-1 → 1 ≤ m → m < k →
    2*k < n → G.Connected → Even n →
    ∀ r < k-2, (l+2 ≤ 2*r ∨ m ≤ 2*r) →
      (∃ D : SimpleGraph (Fin n), D ≤ G ∧ D.IsRegularOfDegree r ∧ D.lineGraph.Colorable r) →
      ∃ E : SimpleGraph (Fin n), E ≤ G ∧ E.IsRegularOfDegree (r+1) ∧ E.lineGraph.Colorable (r+1)

def H2 : Prop :=
  ∀ n k l m : ℕ, 150 < n → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsSRGWith n k l m → 4 ≤ k → k < n-1 → 1 ≤ m → m < k →
    2*k < n → G.Connected → Even n →
    ∀ r < k-2, (l+2 ≤ 2*r ∨ m ≤ 2*r) →
      (∃ D : SimpleGraph (Fin n), D ≤ G ∧ D.IsRegularOfDegree r ∧ D.lineGraph.Colorable r) →
      ∃ E : SimpleGraph (Fin n), E ≤ G ∧ E.IsRegularOfDegree (r+1) ∧ E.lineGraph.Colorable (r+1)

theorem main : H1 → H2 → OMA.R_arxiv_1810_06660_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 n k l m hhi
  by_cases h : n ≤ 150
  · exact h1 n k l m h
  · exact h2 n k l m (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_1810_06660_R1_H2_R2_H1_R1_H1_R1
