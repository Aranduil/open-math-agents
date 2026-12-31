import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R1_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R1_H2_R1_H1_R1

open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2
open SimpleGraph

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → 5 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2 * k - 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber →
    (∀ v : V, 2 * k - 3 ≤ ((SimpleGraph.fromRel D.Adj).neighborSet v).ncard) →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      ¬ (∃ r : Fin k, ∀ x : Fin k, x ≠ r → T.Adj r x ∨ T.Adj x r) →
      ¬ (∀ a b c : Fin k, (T.Adj a b → T.Adj a c → b = c) ∧ (T.Adj b a → T.Adj c a → b = c)) →
      ContainsSubdigraph D T

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → 5 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2 * k - 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber →
    (∀ v : V, 2 * k - 3 ≤ ((SimpleGraph.fromRel D.Adj).neighborSet v).ncard) →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      ¬ (∃ r : Fin k, ∀ x : Fin k, x ≠ r → T.Adj r x ∨ T.Adj x r) →
      ¬ (∀ a b c : Fin k, (T.Adj a b → T.Adj a c → b = c) ∧ (T.Adj b a → T.Adj c a → b = c)) →
      ContainsSubdigraph D T

theorem main : H1 → H2 → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R1_H2_R1_H1_R1
