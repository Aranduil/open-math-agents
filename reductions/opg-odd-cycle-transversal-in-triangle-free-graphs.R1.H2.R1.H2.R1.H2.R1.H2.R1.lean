import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H2_R1_H2_R1

/-!
This is a split by whether the edge count is at least 37/200 of the square of the vertex count.
It proves nothing by itself.
-/

namespace OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph
open scoped Classical

/-- The parent's asymptotic two-colouring bound for graphs with 37 n² ≤ 200 e. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ (W : Type) [Fintype W] (K : SimpleGraph W),
    N ≤ Fintype.card W → Maximal (fun H => H.CliqueFree 3) K →
    37 * Fintype.card W ^ 2 ≤ 200 * K.edgeSet.ncard →
    ∃ c : W → Fin 2, 25 * k * (K ⊓ fromRel (fun u v => c u = c v)).edgeSet.ncard ≤
      (k + 1) * Fintype.card W ^ 2

/-- The same bound for graphs with 3197 n² ≤ 20000 e and 200 e < 37 n². -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ (W : Type) [Fintype W] (K : SimpleGraph W),
    N ≤ Fintype.card W → Maximal (fun H => H.CliqueFree 3) K →
    3197 * Fintype.card W ^ 2 ≤ 20000 * K.edgeSet.ncard →
    200 * K.edgeSet.ncard < 37 * Fintype.card W ^ 2 →
    ∃ c : W → Fin 2, 25 * k * (K ⊓ fromRel (fun u v => c u = c v)).edgeSet.ncard ≤
      (k + 1) * Fintype.card W ^ 2

theorem main : H1 → H2 → OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hhi hlo k hk
  obtain ⟨A, ha⟩ := hlo k hk
  obtain ⟨B, hb⟩ := hhi k hk
  refine ⟨max A B, ?_⟩
  intro W _ K hn hm hd
  rcases lt_or_ge (200 * K.edgeSet.ncard) (37 * Fintype.card W ^ 2) with h | h
  · exact ha W K ((le_max_left _ _).trans hn) hm hd h
  · exact hb W K ((le_max_right _ _).trans hn) hm h

end OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H2_R1_H2_R1_H2_R1
