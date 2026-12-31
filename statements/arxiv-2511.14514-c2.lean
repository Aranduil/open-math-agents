-- corrects: arxiv-2511.14514
import Mathlib

/-!
# The edge-irregulator conjecture `Ie(G) ≤ m/3 + c` for connected graphs

Source: https://arxiv.org/abs/2511.14514, *Graph Irregularity via Edge Deletions*, Conjecture 1
(Bensmail et al.): there is an absolute constant `c` such that every connected graph `G` with `m`
edges satisfies `Ie(G) ≤ m/3 + c`.

* A graph is locally irregular if no two adjacent vertices have the same degree.
* `Ie(G)` is the least number of edges whose deletion makes `G` locally irregular.

Connectedness is part of the conjecture: the source notes that disjoint copies of `K₂` violate
the bound. The parent `arxiv-2511.14514` only computes `Ie` of complete bipartite graphs, which is
Theorem 10 of the source.
-/

namespace OMA.S_arxiv_2511_14514_c2

/-- No two adjacent vertices have the same degree. -/
def LocallyIrregular {V : Type} (H : SimpleGraph V) : Prop :=
  ∀ u v : V, H.Adj u v → (H.neighborSet u).ncard ≠ (H.neighborSet v).ncard

/-- `Ie(G)`: the least number of edges whose deletion leaves a locally irregular graph. -/
noncomputable def edgeIrregulator {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Set (Sym2 V), S ⊆ G.edgeSet ∧ S.ncard = k ∧
    LocallyIrregular (G.deleteEdges S)}

/-- Conjecture 1 of the source: `Ie(G) ≤ m/3 + c` for every finite connected graph with `m`
edges, with an absolute constant `c`. -/
theorem main : ∃ c : ℝ, ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.Connected →
    (edgeIrregulator G : ℝ) ≤ (G.edgeSet.ncard : ℝ) / 3 + c := by
  sorry

end OMA.S_arxiv_2511_14514_c2
