-- corrects: arxiv-2212.06563
import Mathlib

/-!
# Extremal graphs for Cranston's conjecture: all sparse graphs without a proper conflict-free c-coloring (Wang and Yang)

Source: https://arxiv.org/abs/2212.06563 (Tao Wang and Xiaojing Yang, On odd colorings of sparse
graphs), Theorems 1.3 and 3.2.

The problem asks: Cho et al. proved that for c ≥ 5 a graph whose maximum average degree is at most
4c/(c+2) has a proper conflict-free c-coloring unless it contains the graph SK_(c+1), "however, they
did not provide all the extremal non-colorable graphs G with mad(G) = 4c/(c+2), which remains an open
question of interest". The paper answers this for every c ≥ 5, and this edition states that answer.

Earlier work. The theorems are those of Wang and Yang; the bound without the extremal graphs is due to
Cho, Choi, Kwon and Park, and the conjecture is due to Cranston. Only this Lean statement and its proof
are claimed here. The parent statement arxiv-2212.06563 states only that Cranston's conjecture fails for
c = 4 (the 5-cycle), and the review of the parent (issue 200801, @CydeWeys) notes that this is "rather
than the extremal mad(G) = 4c/(c+2) characterization".
Google DeepMind's Lean formalization of Cranston, *Odd colorings of sparse graphs*
(https://arxiv.org/abs/2201.01455; github.com/google-deepmind/formal-papers-2022, folder
arxiv/2201.01455) already proves the odd-coloring bounds for c = 5 and c = 6: mad(G) < 20/7 gives an
odd 5-coloring and mad(G) < 3 an odd 6-coloring (oddChromaticNumber_le_five_of_maxAverageDegree_lt,
oddChromaticNumber_le_six_of_maxAverageDegree_lt_three), and mad(G) ≤ 20/7 with no subgraph isomorphic
to SK_6 gives an odd 5-coloring (oddChromaticNumber_le_five_of_maxAverageDegree_le_of_free). The
statements here for proper conflict-free colorings, the equality case and the classes 𝒢_c for every
c ≥ 5 are not in that file.

Definitions.
* A proper conflict-free c-coloring is a proper c-coloring in which every vertex with a neighbor has a
  color that appears exactly once in its neighborhood. In an odd c-coloring some color appears an odd
  number of times there.
* mad(G) is the largest average degree of a nonempty subgraph. Deleting edges never increases the
  average degree, so it is enough to look at the induced subgraphs G[S], as the parent does.
  `MadLe G r` says mad(G) ≤ r and `MadLt G r` says mad(G) < r.
* `subdividedK n` is SK_n, the complete graph on n vertices with every edge subdivided once. Its vertices
  are the n branch vertices and one vertex for each edge.
* `InClass G c` says that G belongs to the class 𝒢_c of the paper: G has an induced subgraph isomorphic to
  SK_(c+1) in which each subdivision vertex has degree 2 also in G.

What is stated, for every c ≥ 5 and every finite simple graph G.
* If mad(G) ≤ 4c/(c+2), then G has no proper conflict-free c-coloring if and only if G is in 𝒢_c
  (Theorem 1.3).
* If mad(G) ≤ 4c/(c+2), then G has no odd c-coloring if and only if G is in 𝒢_c (Theorem 3.2).
* If mad(G) < 4c/(c+2), then G has a proper conflict-free c-coloring, so the graphs found above all have
  mad(G) equal to 4c/(c+2) and are exactly the extremal ones.

Not stated: the results of the paper for c = 4 (Theorem 1.5, with the smaller bound 22/9) and for planar
graphs (Theorem 1.8). For c = 4 the bound 4c/(c+2) itself fails, which is the parent statement.
-/

namespace OMA.S_arxiv_2212_06563_c2

/-- Average degree of the induced subgraph `G[S]` (degree sum divided by the number of vertices). -/
def avgDegOn {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℚ :=
  (((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card : ℚ) / S.card

/-- The maximum average degree of `G` is at most `r`. -/
def MadLe {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℚ) : Prop :=
  ∀ S : Finset V, S.Nonempty → avgDegOn G S ≤ r

/-- The maximum average degree of `G` is less than `r`. -/
def MadLt {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℚ) : Prop :=
  ∀ S : Finset V, S.Nonempty → avgDegOn G S < r

/-- `f` is a proper conflict-free `c`-coloring of `G`. -/
def IsConflictFree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℕ) (f : V → Fin c) : Prop :=
  (∀ u v, G.Adj u v → f u ≠ f v) ∧
    ∀ v, (∃ u, G.Adj v u) →
      ∃ a : Fin c, (Finset.univ.filter (fun u => G.Adj v u ∧ f u = a)).card = 1

/-- `f` is an odd `c`-coloring of `G`. -/
def IsOddColoring {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℕ) (f : V → Fin c) : Prop :=
  (∀ u v, G.Adj u v → f u ≠ f v) ∧
    ∀ v, (∃ u, G.Adj v u) →
      ∃ a : Fin c, Odd ((Finset.univ.filter (fun u => G.Adj v u ∧ f u = a)).card)

/-- The complete graph on `n` vertices with every edge subdivided once: the branch vertex `i` is joined
to the subdivision vertex of the edge `e` exactly when `i` is an end of `e`. -/
def subdividedK (n : ℕ) : SimpleGraph (Fin n ⊕ {e : Sym2 (Fin n) // ¬ e.IsDiag}) :=
  SimpleGraph.fromRel fun x y => ∃ i e, x = Sum.inl i ∧ y = Sum.inr e ∧ i ∈ e.1

/-- The class 𝒢_c: `G` has an induced subgraph isomorphic to `SK_(c+1)` whose subdivision vertices all
have degree 2 in `G`. -/
def InClass {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℕ) : Prop :=
  ∃ φ : subdividedK (c + 1) ↪g G, ∀ e, G.degree (φ (Sum.inr e)) = 2

theorem main : ∀ c : ℕ, 5 ≤ c → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj],
    (MadLe G (4 * (c : ℚ) / ((c : ℚ) + 2)) →
      ((¬ ∃ f : V → Fin c, IsConflictFree G c f) ↔ InClass G c) ∧
      ((¬ ∃ f : V → Fin c, IsOddColoring G c f) ↔ InClass G c)) ∧
    (MadLt G (4 * (c : ℚ) / ((c : ℚ) + 2)) → ∃ f : V → Fin c, IsConflictFree G c f) := by
  sorry

end OMA.S_arxiv_2212_06563_c2
