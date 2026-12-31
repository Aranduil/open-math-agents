import OMAReductions.R_opg_coloring_and_immersion_R1_H2_R2_H1_R1

/-!
Bisect H1 at t = 150.
-/

namespace OMA.R_opg_coloring_and_immersion_R1_H2_R2_H1_R1_H1_R1

open OMA.S_opg_coloring_and_immersion SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ t : ℕ, t ≤ 150 → 8 ≤ t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (t : ℕ∞) ≤ G.chromaticNumber →
    G.CliqueFree t →
    (∀ v : V, ∃ w : V, G.Adj v w) →
    (∀ u v : V, G.Adj u v → (G.deleteEdges {s(u, v)}).Colorable (t - 1)) →
    (∀ u v w : V, G.Adj u v → G.Adj v w → u ≠ w → ¬ G.Adj u w →
      (SimpleGraph.fromEdgeSet ((G.edgeSet \ {s(u, v), s(v, w)}) ∪ {s(u, w)})).Colorable (t - 1)) →
    (∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      t - 1 ≤ ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card) →
    (∃ v : V, ((univ : Finset V).filter (G.Adj v)).card < 11 * t + 7) →
    ImmersesComplete G t

def H2 : Prop :=
  ∀ t : ℕ, 150 < t → t ≤ 300 → 8 ≤ t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (t : ℕ∞) ≤ G.chromaticNumber →
    G.CliqueFree t →
    (∀ v : V, ∃ w : V, G.Adj v w) →
    (∀ u v : V, G.Adj u v → (G.deleteEdges {s(u, v)}).Colorable (t - 1)) →
    (∀ u v w : V, G.Adj u v → G.Adj v w → u ≠ w → ¬ G.Adj u w →
      (SimpleGraph.fromEdgeSet ((G.edgeSet \ {s(u, v), s(v, w)}) ∪ {s(u, w)})).Colorable (t - 1)) →
    (∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      t - 1 ≤ ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card) →
    (∃ v : V, ((univ : Finset V).filter (G.Adj v)).card < 11 * t + 7) →
    ImmersesComplete G t

theorem main : H1 → H2 → OMA.R_opg_coloring_and_immersion_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 t hhi
  by_cases h : t ≤ 150
  · exact h1 t h
  · exact h2 t (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_coloring_and_immersion_R1_H2_R2_H1_R1_H1_R1
