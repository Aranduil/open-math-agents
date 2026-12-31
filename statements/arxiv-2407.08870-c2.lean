-- corrects: arxiv-2407.08870
import Mathlib

/-!
# Tight lower bounds for the 1-nearly edge independence number with given maximum degree

Source arXiv 2407.08870 (Zekhaya B. Shozi, The 1-nearly edge independence number of a graph,
11 July 2024). The site displays the problem as follows (problem page
lefttosolve.com/p/arxiv-2407.08870, read 30 December 2026 14:27 UTC, quoted word for word).

  Lastly, we pose an open problem for further exploration of this study.

  Let $G = (V(G), E(G))$ be a graph. The maximum cardinality of a set $M_k \subseteq E(G)$ such that $M_k$ contains exactly $k$-pairs of adjacent edges of $G$ is called the $k$-nearly edge independence number of $G$, and is denoted by $α'_k(G)$. In this paper we study $α_1'(G)$. In particular, we prove a tight lower (resp. upper) bound on $α_1(G)$ if $G$ is a graph with given number of vertices. Furthermore, we present a characterisation of the general (resp. connected) graphs with given number of vertices and smallest $1$-nearly edge independence number. Lastly, we pose an open problem for further exploration of this study.

The open problem it poses is Question 1 of Section 4 of the paper, quoted from arXiv v1.

  Can we find a tight lower bound on α′₁(G) if G is a graph of order n and 3 ≤ Δ(G) ≤ n − 2?
  Can we characterise all the extremal graphs achieving equality on this bound?

The merged statement arxiv-2407.08870 is the conjunction of the paper's Theorems 1 to 3 and
leaves this question out (jswiergo, review issue 164714; the parent and its merged proof are by
marcusbuffett, PRs 52298 and 56404). Section 4 comes from the connected case
of Theorem 3, while the words of the question allow every graph, so both readings are answered.

Stated here, for simple graphs on n labelled vertices with maximum degree d, 3 ≤ d ≤ n − 2, and
t = ⌈(n − 1)/d⌉, written (n + d − 2)/d in natural-number division.
* Every such graph has α′₁ ≥ 2, with equality exactly when some vertex v of degree d meets every
  edge, except that for d = 3 edges between two neighbours of v are also allowed (a star with
  isolated vertices, plus edges among the three leaves when d = 3). Such a graph exists.
* Every connected such graph has α′₁ ≥ t + 1, with equality exactly when n ≤ 2t + 2 or the
  matching number of the graph is t. A connected such graph with α′₁ = t + 1 exists.
For n > 2t + 2 the extremal connected graphs are given through their matching number, not as a
list of graphs; no list of isomorphism types is given here, since none is known to be short.

Credits. The definitions follow the paper. The bounds, the equality conditions and the proof are
from a plan by a Codex worker of this account (30 December 2026), with no earlier published
answer to Question 1 found. Only the Lean proof is claimed.
-/

namespace OMA.S_arxiv_2407_08870_c2

open SimpleGraph Classical

/-- Two edges meet when they share a vertex. -/
def meet {n : ℕ} (e f : Sym2 (Fin n)) : Prop :=
  ∃ v, v ∈ e ∧ v ∈ f

/-- A set of edges of `G` with exactly one pair of distinct edges that meet. -/
def onePair {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
  ∃ e ∈ M, ∃ f ∈ M, e ≠ f ∧ meet e f ∧
    ∀ p ∈ M, ∀ q ∈ M, p ≠ q → meet p q → (p = e ∧ q = f) ∨ (p = f ∧ q = e)

/-- The 1-nearly edge independence number α′₁(G). -/
noncomputable def alpha {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Finset (Sym2 (Fin n)))).filter (onePair G)).sup Finset.card

/-- A matching of `G`: edges of `G`, no two distinct ones meeting. -/
def isMatching {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ meet e f

/-- The matching number of `G`. -/
noncomputable def matchNum {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Finset (Sym2 (Fin n)))).filter (isMatching G)).sup Finset.card

/-- A vertex of degree `d` meets every edge, except that for `d = 3` edges between two of its
neighbours are allowed. -/
def starForm {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∃ v, G.degree v = d ∧ ∀ x y, G.Adj x y →
    x = v ∨ y = v ∨ (d = 3 ∧ G.Adj v x ∧ G.Adj v y)

theorem main : ∀ (n d : ℕ), 3 ≤ d → d + 2 ≤ n →
    (∀ G : SimpleGraph (Fin n), G.maxDegree = d →
      2 ≤ alpha G ∧ (alpha G = 2 ↔ starForm G d)) ∧
    (∃ G : SimpleGraph (Fin n), G.maxDegree = d ∧ alpha G = 2) ∧
    (∀ G : SimpleGraph (Fin n), G.maxDegree = d → G.Connected →
      (n + d - 2) / d + 1 ≤ alpha G ∧
      (alpha G = (n + d - 2) / d + 1 ↔
        n ≤ 2 * ((n + d - 2) / d) + 2 ∨ matchNum G = (n + d - 2) / d)) ∧
    (∃ G : SimpleGraph (Fin n), G.maxDegree = d ∧ G.Connected ∧
      alpha G = (n + d - 2) / d + 1) := by
  sorry

end OMA.S_arxiv_2407_08870_c2
