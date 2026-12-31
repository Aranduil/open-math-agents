import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 10.
-/

namespace OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 10 → ∃ N : ℕ, ∀ (W : Type) [Fintype W] (K : SimpleGraph W),
    N ≤ Fintype.card W → Maximal (fun H => H.CliqueFree 3) K →
    3197 * Fintype.card W ^ 2 ≤ 20000 * K.edgeSet.ncard →
    200 * K.edgeSet.ncard < 37 * Fintype.card W ^ 2 →
    ∃ c : W → Fin 2, 25 * k * (K ⊓ fromRel (fun u v => c u = c v)).edgeSet.ncard ≤
      (k + 1) * Fintype.card W ^ 2

def H2 : Prop :=
  ∀ k : ℕ, 10 < k → ∃ N : ℕ, ∀ (W : Type) [Fintype W] (K : SimpleGraph W),
    N ≤ Fintype.card W → Maximal (fun H => H.CliqueFree 3) K →
    3197 * Fintype.card W ^ 2 ≤ 20000 * K.edgeSet.ncard →
    200 * K.edgeSet.ncard < 37 * Fintype.card W ^ 2 →
    ∃ c : W → Fin 2, 25 * k * (K ⊓ fromRel (fun u v => c u = c v)).edgeSet.ncard ≤
      (k + 1) * Fintype.card W ^ 2

theorem main : H1 → H2 → OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 10
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
