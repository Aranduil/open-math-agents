import OMAReductions.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1_H2_R1_H1_R1

/-!
Refine H2 at g = 300.
-/

namespace OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ g k : ℕ, 150 < g → g ≤ 300 → g ≤ 300 → 0 < g → 0 < k → ∃ d : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    d * Fintype.card V ≤ 2 * G.edgeSet.ncard →
      ∃ H : G.Subgraph, H.verts.Nonempty ∧
        k * H.verts.ncard ≤ 2 * H.edgeSet.ncard ∧ (g : ℕ∞) < H.coe.egirth

def H2 : Prop :=
  ∀ g k : ℕ, 300 < g → g ≤ 300 → 0 < g → 0 < k → ∃ d : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    d * Fintype.card V ≤ 2 * G.edgeSet.ncard →
      ∃ H : G.Subgraph, H.verts.Nonempty ∧
        k * H.verts.ncard ≤ 2 * H.edgeSet.ncard ∧ (g : ℕ∞) < H.coe.egirth

theorem main : H1 → H2 → OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 g k hlo
  by_cases h : g ≤ 300
  · exact h1 g k hlo h
  · exact h2 g k (Nat.lt_of_not_ge h)

end OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1_H2_R1_H1_R1_H2_R1
