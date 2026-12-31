-- corrects: arxiv-2007.11051
import Mathlib

/-!
# Draconian sequences of every outerplane graph (count form of Conjecture 36 of Davis and Chen)

Source: Robert Davis and Tianran Chen, *Computing Volumes of Adjacency Polytopes via
Draconian Sequences*, arXiv:2007.11051 (Electronic J. Combin. 29(1), 2022, P1.61),
https://arxiv.org/abs/2007.11051, Conjecture 36.

The conjecture: for every outerplane graph `G` the normalized volume of the PQ-type adjacency
polytope of `G` is given by Equation (9) of the paper, the product over all blocks `B` of `G` of
`2 ^ (1 + S(B)) * prod_F deg(v_F)` with `S(B) = sum_F (deg(v_F) - 3)`, where `F` runs over the
bounded faces of `B` and `deg(v_F)` is the degree of `F` in the extended weak dual of `B`. The
paper proves this for graphs whose blocks come from cycles by two operations (Theorem 34 and
Corollary 35) and says that a proof for all outerplane graphs eludes the authors.

What is stated here is the count form of the conjecture, for all outerplane graphs. The paper
turns the volume into a count: Theorem 8 there (which rests on Theorems 11.3 and 12.2 of
Postnikov, *Permutohedra, associahedra, and beyond*) says that for connected `G` the normalized
volume is the number of `D(G)`-draconian sequences, and Proposition 12 there says that it is
multiplicative over connected components. These two results are cited, not proved: the polytope
and its volume are not formalized in this file. The flagged parent uses the same count.

`main` has three parts, for every outerplane graph `G`:
1. `draconianCount G`, the product over the connected components of `G` of the numbers of
   draconian sequences, equals the product over the blocks in Equation (9).
2. If `G` is connected, `draconianCount G` is the number of draconian sequences of `G` itself.
3. If `G` is connected and has an edge and no cut vertex, the number of draconian sequences of `G`
   is `2 ^ (1 + S(G))` times the product of the degrees of all bounded faces (Theorem 34 of the
   paper without its restriction on how `G` is built).

How the terms are read.

* Outerplane graphs. A plane graph with all vertices on the outer face can be drawn with the same
  bounded faces, its vertices in convex position and its edges as straight segments that do not
  cross. `Outerplane` is this drawing: the vertices `0, ..., N - 1` lie in this order on a circle.
  So every outerplanar graph is isomorphic to one drawn this way, and the number of draconian
  sequences does not depend on the labelling (Remark 9 of the paper).
* Faces. The bounded faces of such a drawing are the polygons whose sides are edges and whose
  diagonals are not. Every side of `F` borders one other bounded face or the outer face, so the
  degree of `F` in the extended weak dual is its number of corners, `F.card`.
* Blocks are the maximal connected subgraphs with at least one edge and no cut vertex. A block
  with a single edge has no bounded face and contributes the factor 2.
* Isolated vertices: a correction of the printed formula. The paper lets an isolated vertex be a
  block, and then Equation (9) read literally gives it the factor 2, although its normalized volume
  is 1. Here an isolated vertex is not a block and contributes the factor 1.

Earlier work: the flagged parent statement (marcusbuffett) is Proposition 10 of the paper, the
count for a complete graph minus a matching, with a Lean proof. CydeWeys pointed out in review issue 200219 (5 December 2026)
that this is not the conjecture about outerplanar graphs. Davis, Jakovleski and Pan
(arXiv:2202.09853) extend the triangle recurrence of the paper to complete graphs with triangles
glued on the edges of a matching.

Credit: @pankajarm
-/

namespace OMA.S_arxiv_2007_11051_c2

open Finset

open Classical in
/-- The closed neighbourhood of a set `I` of vertices: `I` and all neighbours of `I`. -/
noncomputable def closedNbhd {V : Type*} [Fintype V] (G : SimpleGraph V) (I : Finset V) :
    Finset V :=
  univ.filter fun y => ∃ x ∈ I, x = y ∨ G.Adj x y

/-- The `D(G)`-draconian sequences of a graph with `N` vertices: sequences of nonnegative
integers with sum `N - 1` such that the sum over any nonempty set `I` of vertices is less than
the number of vertices in the closed neighbourhood of `I`. -/
def Draconian {V : Type*} [Fintype V] (G : SimpleGraph V) (a : V → ℕ) : Prop :=
  ∑ x, a x = Fintype.card V - 1 ∧
    ∀ I : Finset V, I.Nonempty → ∑ x ∈ I, a x < (closedNbhd G I).card

open Classical in
/-- The product over the connected components of `G` of their numbers of draconian sequences.
By Theorem 8 and Proposition 12 of the source this is the normalized volume of the PQ-type
adjacency polytope of `G`. -/
noncomputable def draconianCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∏ c : G.ConnectedComponent, Nat.card {a : c.supp → ℕ // Draconian (G.induce c.supp) a}

/-- `G` is drawn with its vertices `0, 1, ..., N - 1` in this order on a circle and with
straight edges, and no two edges cross. -/
def Outerplane {N : ℕ} (G : SimpleGraph (Fin N)) : Prop :=
  ∀ p q r s : Fin N, p < q → q < r → r < s → ¬ (G.Adj p r ∧ G.Adj q s)

/-- `F` is the set of corners of a bounded face of the drawing: a polygon with at least three
corners whose sides are edges of `G` and whose diagonals are not. -/
def IsFace {N : ℕ} (G : SimpleGraph (Fin N)) (F : Finset (Fin N)) : Prop :=
  3 ≤ F.card ∧ ∀ x ∈ F, ∀ y ∈ F, x < y →
    (G.Adj x y ↔ (∀ z ∈ F, ¬ (x < z ∧ z < y)) ∨ (∀ z ∈ F, x ≤ z ∧ z ≤ y))

/-- `B` induces a connected subgraph with at least one edge and without a cut vertex. -/
def Nonseparable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (B : Finset V) : Prop :=
  2 ≤ B.card ∧ (G.induce (B : Set V)).Connected ∧
    ∀ x ∈ B, (G.induce ((B.erase x : Finset V) : Set V)).Connected

/-- `B` is the vertex set of a block of `G`: a maximal nonseparable set. -/
def IsBlock {V : Type*} [DecidableEq V] (G : SimpleGraph V) (B : Finset V) : Prop :=
  Nonseparable G B ∧ ∀ C : Finset V, Nonseparable G C → B ⊆ C → C = B

open Classical in
theorem main : ∀ (N : ℕ) (G : SimpleGraph (Fin N)), Outerplane G →
    (draconianCount G = ∏ B ∈ univ.filter (IsBlock G),
      2 ^ (1 + ∑ F ∈ univ.filter (fun F => IsFace G F ∧ F ⊆ B), (F.card - 3)) *
        ∏ F ∈ univ.filter (fun F => IsFace G F ∧ F ⊆ B), F.card) ∧
    (G.Connected → draconianCount G = Nat.card {a : Fin N → ℕ // Draconian G a}) ∧
    (Nonseparable G univ → Nat.card {a : Fin N → ℕ // Draconian G a} =
      2 ^ (1 + ∑ F ∈ univ.filter (IsFace G), (F.card - 3)) *
        ∏ F ∈ univ.filter (IsFace G), F.card) := by
  sorry

end OMA.S_arxiv_2007_11051_c2
