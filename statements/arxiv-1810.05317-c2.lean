-- corrects: arxiv-1810.05317
import Mathlib

/-!
# The independence equivalence class of every odd cycle

Source: Iain Beaton, Jason I. Brown and Ben Cameron, *Independence equivalence classes of paths
and cycles*, https://arxiv.org/abs/1810.05317 (2018). The odd case it left open was settled by
Boon Leong Ng, *Independence equivalence classes of cycles*, https://arxiv.org/abs/2104.10080,
Discrete Math. 344 (12) (2021) 112605, Theorem 6 in the arXiv version. Ng's proof uses the
classification of the connected graphs in the class (`C_n` and `D_n`) by M. R. Oboudi (Some results on the
independence polynomial of unicyclic graphs, Discuss. Math. Graph Theory 38 (2) (2018) 515-524;
Ng's Proposition 4), and Ng notes that the graph `C_3 ∪ G_d` was missing from the earlier lists.
Credit: @pankajarm

What the source asks. Two graphs are independence equivalent if they have the same independence
polynomial `I(G, x) = Σ_k i_k(G) x^k`, where `i_k(G)` is the number of independent sets of size
`k`. The source determines the independence equivalence class of every even cycle and says: the
odd case is still open, although for a prime `p ≥ 5` the class of `C_(p^k)` consists of only two
graphs, `C_(p^k)` and `D_(p^k)`.

What is stated here: the class of every odd cycle, as found by Ng. For odd `n ≥ 3`, a finite
simple graph has the independence polynomial of the cycle `C_n` if and only if it is isomorphic
to `C_n` or to `D_n`, or `n = 9` and it is one of four further graphs, or `n = 15` and it is one
of six further graphs; and the graphs listed for one `n` are pairwise non-isomorphic, so the class
has exactly 1 graph for `n = 3`, 6 for `n = 9`, 8 for `n = 15` and 2 for every other odd `n`.

What was wrong with the former edition. The merged statement of this problem (JeremyDevs,
upstream pull requests 104841 and 104951; review issue 267241) states only that the independence
equivalence classes of even paths can be arbitrarily large, which the source proves itself. The
odd cycles, the case the source leaves open, were not stated.

Earlier Lean work. DeepMind's file PaperLib/Combinatorics/Domination/Independence.lean (public
since 4 December 2026) cites Ng's paper and proves lemmas from it: the independence polynomials
of paths and cycles, their roots, and that the polynomial of the cycle is not zero at `-1`, at
`-1/3` for even `n` and at `-1/2` for odd `n`. It has no theorem on independence equivalence and
no classification. The proof here is our own.

Conventions.
* `indepPoly G` is the independence polynomial (as in the merged statement of this problem): the
  sum of `X ^ |S|` over all independent sets `S` of `G`, with natural number coefficients. The
  graph may have any finite vertex type.
* `C_n` is Mathlib's `SimpleGraph.cycleGraph n` on `Fin n`.
* `D_n` (`dGraph n`) is the triangle on `0, 1, 2` with the path `2 - 3 - ... - (n-1)` attached at
  `2`, the graph of Figure 1 of Ng's paper. For `n = 3` it is the triangle itself, so the class of
  `C_3` is `{C_3}`.
* `ofEdges n L` is the graph on `Fin n` whose edges are the pairs in the list `L`.
* `extra9` lists the graphs `C_3 ∪ G_a`, `C_3 ∪ G_b`, `C_3 ∪ G_c`, `C_3 ∪ G_d` of Ng's Figure 2,
  each on `Fin 9` with the triangle on `0, 1, 2`: `G_a` is a triangle with a pendant vertex at one
  corner and a pendant path of two edges at another, `G_b` is a 4-cycle with a pendant path of two
  edges, `G_c` is a 5-cycle with a pendant vertex, `G_d` is a triangle with a pendant edge whose
  end carries two pendant vertices.
* `extra15` lists `C_3 ∪ C_5 ∪ G'` and `C_3 ∪ D_5 ∪ G'` for the three graphs `G'_a, G'_b, G'_c`
  of Ng's Figure 3, on `Fin 15` with the triangle on `0, 1, 2`, the `C_5` or `D_5` on `3, ..., 7`
  and `G'` on `8, ..., 14`: `G'_a` is a triangle with a pendant vertex at one corner and a pendant
  path of three edges at another, `G'_b` is a 4-cycle with a pendant path of three edges, `G'_c`
  is a 6-cycle with a pendant vertex.
* Pairwise non-isomorphic: `List.Pairwise` of `IsEmpty (G ≃g H)` over the full list of the class.

The even cycles are not stated here: the source itself proves their classes (Theorem 3.5 there).
-/

namespace OMA.S_arxiv_1810_05317_c2

open Polynomial

open Classical in
/-- The independence polynomial of a finite simple graph. -/
noncomputable def indepPoly {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ[X] :=
  ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v),
    X ^ S.card

/-- `D_n`: the triangle on `0, 1, 2` and the path `2 - 3 - ... - (n-1)`. -/
def dGraph (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => (u.val < 3 ∧ v.val < 3) ∨ (2 ≤ u.val ∧ v.val = u.val + 1)

/-- The graph on `Fin n` whose edges are the pairs of the list `L`. -/
def ofEdges (n : ℕ) (L : List (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => (u.val, v.val) ∈ L

/-- `C_3 ∪ G_a`, `C_3 ∪ G_b`, `C_3 ∪ G_c`, `C_3 ∪ G_d` (Ng, Figure 2). -/
def extra9 : List (SimpleGraph (Fin 9)) :=
  [ofEdges 9 [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (3, 6), (4, 7), (7, 8)],
   ofEdges 9 [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (5, 6), (6, 3), (6, 7), (7, 8)],
   ofEdges 9 [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (5, 6), (6, 7), (7, 3), (7, 8)],
   ofEdges 9 [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (5, 6), (6, 7), (6, 8)]]

/-- `C_3 ∪ C_5 ∪ G'` and `C_3 ∪ D_5 ∪ G'` for `G' = G'_a, G'_b, G'_c` (Ng, Figure 3). -/
def extra15 : List (SimpleGraph (Fin 15)) :=
  [ofEdges 15 [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (5, 6), (6, 7), (7, 3),
     (8, 9), (9, 10), (8, 10), (8, 11), (9, 12), (12, 13), (13, 14)],
   ofEdges 15 [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (5, 6), (6, 7),
     (8, 9), (9, 10), (8, 10), (8, 11), (9, 12), (12, 13), (13, 14)],
   ofEdges 15 [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (5, 6), (6, 7), (7, 3),
     (8, 9), (9, 10), (10, 11), (11, 8), (11, 12), (12, 13), (13, 14)],
   ofEdges 15 [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (5, 6), (6, 7),
     (8, 9), (9, 10), (10, 11), (11, 8), (11, 12), (12, 13), (13, 14)],
   ofEdges 15 [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (5, 6), (6, 7), (7, 3),
     (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 8), (13, 14)],
   ofEdges 15 [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (5, 6), (6, 7),
     (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 8), (13, 14)]]

/-- Ng's theorem: the independence equivalence class of every odd cycle `C_n`, `n ≥ 3`, and the
listed graphs of each class are pairwise non-isomorphic. -/
theorem main :
    (∀ n : ℕ, Odd n → 3 ≤ n → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      indepPoly G = indepPoly (SimpleGraph.cycleGraph n) ↔
        Nonempty (G ≃g SimpleGraph.cycleGraph n) ∨ Nonempty (G ≃g dGraph n) ∨
        (n = 9 ∧ ∃ H ∈ extra9, Nonempty (G ≃g H)) ∨
        (n = 15 ∧ ∃ H ∈ extra15, Nonempty (G ≃g H))) ∧
    (∀ n : ℕ, Odd n → 5 ≤ n → IsEmpty (SimpleGraph.cycleGraph n ≃g dGraph n)) ∧
    (SimpleGraph.cycleGraph 9 :: dGraph 9 :: extra9).Pairwise (fun G H => IsEmpty (G ≃g H)) ∧
    (SimpleGraph.cycleGraph 15 :: dGraph 15 :: extra15).Pairwise
      (fun G H => IsEmpty (G ≃g H)) := by
  sorry

end OMA.S_arxiv_1810_05317_c2
