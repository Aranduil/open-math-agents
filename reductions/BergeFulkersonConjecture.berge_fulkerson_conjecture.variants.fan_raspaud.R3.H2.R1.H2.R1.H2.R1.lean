import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1_H2_R1

/-!
A split of the step by the number of vertices. It proves nothing by itself.
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1_H2_R1_H2_R1

open SimpleGraph BergeFulkersonConjecture

/-- The step for graphs on exactly ten vertices. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = 10 → Even (Fintype.card V) →
    IsCubic G → G.IsBridgeless →
    (¬ ∃ c : Sym2 V → Fin 3, ∀ v w z, G.Adj v w → G.Adj v z →
      c s(v, w) = c s(v, z) → w = z) →
    (¬ ∃ a b d : V, G.Adj a b ∧ G.Adj b d ∧ G.Adj d a) →
    ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet)

/-- The step for graphs on at least twelve vertices. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    12 ≤ Fintype.card V → Even (Fintype.card V) →
    IsCubic G → G.IsBridgeless →
    (¬ ∃ c : Sym2 V → Fin 3, ∀ v w z, G.Adj v w → G.Adj v z →
      c s(v, w) = c s(v, z) → w = z) →
    (¬ ∃ a b d : V, G.Adj a b ∧ G.Adj b d ∧ G.Adj d a) →
    ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet)

/-- The step follows from the two cases. -/
theorem main : H1 → H2 → OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1_H2_R1.H2 := by
  intro ha hb V _ _ G _ hn he
  by_cases h : Fintype.card V = 10
  · exact ha G h he
  · obtain ⟨k, hk⟩ := he
    exact hb G (by omega) ⟨k, hk⟩

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1_H2_R1_H2_R1
