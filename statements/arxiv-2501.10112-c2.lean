-- corrects: arxiv-2501.10112
import Mathlib

/-!
# Which co-bipartite graphs are word-representable

Source: https://arxiv.org/abs/2501.10112 (Biswajit Das and Ramesh Hariharasubramanian, Word-representability of co-bipartite
graph). The problem text on the site: "The authors have stated that it remains an open problem to characterize
word-representable co-bipartite graphs." (The authors are Kitaev and Lozin, in the book Words and Graphs.)

A graph is word-representable if there is a word over its vertices, containing each of them, in which two letters
alternate exactly when they are adjacent (`IsWordRepresentable`, as in the parent statement). A co-bipartite graph has its
vertices split into two cliques, here a set X and its complement Y.

The answer stated here (`main`), for a finite graph G with cliques X and Y, n = |Y|: G is word-representable if and only
if Y can be numbered 0, ..., n-1 around a circle such that every x in X is adjacent to exactly the points of one arc
[D x, F x), of length at most n, and any two arcs are in step: of two vertices of X, one has both ends of its arc not
later than the other, and not more than one turn earlier (`HasArcModel`). This is a finite search over the numberings and
over 0 ≤ D x ≤ n, D x ≤ F x ≤ D x + n. In that case a word with exactly three copies of every letter represents G.
The last part gives one graph that fails the test: a triangle and a complete graph on four vertices, joined by six edges
(such co-bipartite graphs were known before, from the book).

Earlier work. The question has been answered on paper after the source: Srinivasan and Hariharasubramanian,
arXiv:2512.12274 (December 2025), Theorem 15, show that a co-bipartite graph is word-representable exactly when the matrix of
the edges between X and Y has the circularly compatible ones property (M. Safe), and derive a list of forbidden induced
subgraphs (Theorem 18) and a linear-time algorithm; Das and Hariharasubramanian, arXiv:2509.03064 (September 2025), give a condition
on vertex orderings (Theorem 18) and the word with three copies of every letter (Theorem 20). Before that
Chen, Hameed and Kitaev (On the word-representability of K_m-K_n graphs, Discuss. Math. Graph Theory, 2025) had the case
of a clique with at most four vertices, by forbidden induced subgraphs. The criterion here is a form of these results: the condition on the arcs is written for
this proof and plays the part of the circularly compatible ones property, whose arcs also move monotonically around a circle.
What is added is a formal proof, which goes directly from words to arcs and back, without
semi-transitive orientations and without the list of forbidden matrices. The general theory of word-representable graphs has
been in Lean since December 2026: google-deepmind/formal-papers, PaperLib/Combinatorics/WordRepresentable, proves among other
things that a graph is word-representable if and only if it has a semi-transitive orientation. That file has nothing on
co-bipartite graphs; it is not used here, and its equivalence is not what is stated here.

The parent statement arxiv-2501.10112 (proof by @marcusbuffett, pull request 55879) says that complements of paths are
word-representable; the site's review notes that this covers one family and is not a characterization.
-/

namespace OMA.S_arxiv_2501_10112_c2

/-- `x` and `y` alternate in `w`: after deleting every other letter, no two consecutive letters are equal. -/
def Alternate {V : Type} [DecidableEq V] (w : List V) (x y : V) : Prop :=
  (w.filter (fun z => z = x ∨ z = y)).IsChain (· ≠ ·)

/-- The word contains every vertex, and two distinct vertices alternate in it exactly when they are adjacent. -/
def Represents {V : Type} [DecidableEq V] (w : List V) (G : SimpleGraph V) : Prop :=
  (∀ v, v ∈ w) ∧ ∀ x y, x ≠ y → (G.Adj x y ↔ Alternate w x y)

/-- Some word represents the graph. -/
def IsWordRepresentable {V : Type} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ w : List V, Represents w G

/-- The vertices outside `X` can be numbered `0, ..., n - 1` such that every `x` in `X` is adjacent to exactly those in one
arc `[D x, F x)` of the circle of length `n`, and the arcs are in step. -/
def HasArcModel {V : Type} (G : SimpleGraph V) (X : Set V) (n : ℕ) : Prop :=
  ∃ (p : ↥Xᶜ ≃ Fin n) (D F : X → ℕ),
    (∀ x, D x ≤ n ∧ D x ≤ F x ∧ F x ≤ D x + n) ∧
    (∀ x x', (D x ≤ D x' ∧ F x ≤ F x' ∧ F x' ≤ F x + n) ∨ (D x' ≤ D x ∧ F x' ≤ F x ∧ F x ≤ F x' + n)) ∧
    ∀ (x : X) (y : ↥Xᶜ), G.Adj x y ↔ (D x ≤ (p y : ℕ) ∧ (p y : ℕ) < F x) ∨ (p y : ℕ) + n < F x

theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (X : Set V), G.IsClique X → G.IsClique Xᶜ →
      -- the characterization
      (IsWordRepresentable G ↔ HasArcModel G X (Nat.card ↥Xᶜ)) ∧
      -- three copies of every letter are enough
      (IsWordRepresentable G → ∃ w : List V, Represents w G ∧ ∀ v, w.count v = 3)) ∧
    -- the condition is not always met
    (∃ G : SimpleGraph (Fin 7), G.IsClique {0, 1, 2} ∧ G.IsClique {0, 1, 2}ᶜ ∧ ¬ IsWordRepresentable G) := by
  sorry

end OMA.S_arxiv_2501_10112_c2
