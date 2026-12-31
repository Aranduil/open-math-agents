-- corrects: mo-445347
import Mathlib

/-!
# Which cellular embeddings of Eulerian graphs have bipartite duals?

Source: https://mathoverflow.net/questions/445347 (Cyriac Antony, 2023-04-23).
The page has no answer; its one comment (Throckmorton, 2025-03-07) points to
binary De Bruijn graphs, whose embedding with the necklaces as faces (Hales and
Hartsfield, 2006) has a bipartite dual.

The site's question: what conditions ensure that the dual G* of a cellularly
embedded Eulerian graph is bipartite, and is this studied? What counts as an
answer: a proved criterion for G* to be bipartite that goes beyond restating the
alternating-orientation condition, or a reference that contains one. The site
lists as known: Metsidik, Symmetry 13 (2021) 1475 (G is Eulerian iff G* is an
even-face graph), and Archdeacon, Bonnington and Mohar, arXiv 1706.02896.

An orientable cellular embedding (a combinatorial map) is given by a finite set
of darts `D`, a fixed-point-free involution `rev` (the two darts of an edge) and
a permutation `next` (the rotation at each vertex). Vertices are the orbits of
`next`, edges the orbits of `rev`, faces the orbits of `next * rev` (the dart
after `d` on its face is `next (rev d)`). Loops and multiple edges are allowed.
The dual map is `(rev, next * rev)`. Chains over `ZMod 2` on the edges are
written as functions on darts with equal values on the two darts of each edge;
`cycleSpace rev (next * rev)` is the cycle space of G* and
`boundarySpace rev (next * rev)` is spanned by its face boundaries, which are
the vertex stars of G. A chain has an even number of edges exactly when 4
divides the number of darts where it is 1.

The theorem states:
1. (the parent statement) G* is bipartite iff the edges can be oriented with
   incoming and outgoing darts alternating around every vertex; this is the
   criterion the asker already quotes in the PS of the question.
2. The criterion asked for. For a connected map and EVERY family of dual cycles
   that together with the vertex stars of G spans the cycle space of G*
   (a homology basis of the surface, modulo 2): G* is bipartite iff G is
   Eulerian and every member of the family has an even number of edges.
3. Such a family exists with 2g members, where V - E + F = 2 - 2g. So bipartite
   duality of an embedded Eulerian graph is decided by the parities of 2g dual
   cycles.
4. In particular, on the sphere (V - E + F = 2) G* is bipartite iff G is
   Eulerian (the plane theorem quoted in the question, for combinatorial maps).
5. Which graphs have such an embedding: a finite multigraph (darts with `rev`
   and a vertex map `vert`) has all degrees even iff it has an orientable
   embedding (a rotation `next` that preserves `vert` and is transitive on the
   darts at each vertex) whose dual is bipartite.

References.
- Part 5 is a published result: Dunshee and Ellingham, A Fano framework for
  embeddings of graphs in surfaces, arXiv 2501.00596 (2024), Section 4.2.6
  (condition (101), 2-face-colourable embeddings): a connected graph has a
  2-face-colourable embedding iff it is Eulerian, by Lemma 4.4 and Corollary 4.5
  (every Eulerian graph has an orientable, 2-face-colourable and directable
  embedding); the necessity is credited there to Lins, Theorem 2.9(b) of his
  thesis, and Lemma 4.4 is implicit in Bonnington, Conder, Morton and McKenna,
  Embedding digraphs on orientable surfaces, J. Combin. Theory Ser. B 85 (2002).
  Their Theorem 3.11 is R.-X. Hao's Lemma 4.1 (Ars Math. Contemp. 14, 2018): an
  orientable embedding is directable iff it is 2-face-colourable.
- Parts 2 to 4 are the ZMod 2 cellular homology of a closed orientable surface
  (H_1 of dimension 2g) applied to the two-colouring of faces: G* is bipartite
  iff the chain of all edges is a sum of face boundaries, iff it is orthogonal
  to the cycle space of G*.

Earlier work in Lean, named here; the proof of this file is independent.
- Part 1 is the merged parent statement upstream (pull request 193235, flagged
  in review issue 199629 for stating only the PS criterion). AndrewG179's
  pull request 173576 (2026-12-01) proves another form of it: for a connected
  map with even degrees, G* is bipartite iff walks through darts never return
  to the start with the wrong parity.
- google-deepmind/formal-papers, folder PaperLib/Combinatorics/RibbonGraph
  (commit 73c76b4ba558, 2026-12-04): Hypermap.lean proves the parent criterion
  (isFaceBipartite_iff_exists_isFaceConsistent); CleanMap/DegreeFormula.lean
  proves that a face-bipartite map has even vertex degrees, with examples on the
  torus; CutCycleDuality.lean defines the cut and cycle spaces modulo 2, their
  dimensions for connected maps, and proves that the cut space equals the dual
  cycle space for planar maps, from which part 4 is a short step. Parts 2 and 3
  are short linear algebra on top of what that file has (cut and cycle spaces,
  their adjointness and dimensions), but neither statement is in it; part 5 is
  the part with a longer proof of its own.
-/

namespace OMA.S_mo_445347_c2

open Finset

/-- Darts in the same face belong to the same orbit of the face successor. -/
abbrev Face {D : Type*} (rev next : Equiv.Perm D) :=
  Quot (fun a b : D => b = next (rev a))

/-- Vertices are the orbits of the rotation. -/
abbrev Vert {D : Type*} (next : Equiv.Perm D) :=
  Quot (fun a b : D => b = next a)

/-- Edges are the orbits of the reversal. -/
abbrev Edge {D : Type*} (rev : Equiv.Perm D) :=
  Quot (fun a b : D => b = rev a)

/-- The dual is bipartite: the faces can be coloured with two colours so that
the two sides of every edge get different colours. -/
def BipartiteDual {D : Type*} (rev next : Equiv.Perm D) : Prop :=
  ∃ color : Face rev next → Bool, ∀ d : D,
    color (Quot.mk _ (rev d)) = !(color (Quot.mk _ d))

/-- The map is connected: reversal and rotation together reach every dart. -/
def MapConnected {D : Type*} (rev next : Equiv.Perm D) : Prop :=
  ∀ x y : D, Relation.EqvGen (fun a b : D => b = rev a ∨ b = next a) x y

/-- Every vertex has even degree. -/
def Eulerian {D : Type*} (next : Equiv.Perm D) : Prop :=
  ∀ d : D, Even (Function.minimalPeriod next d)

/-- The cycle space: edge chains whose sum over the darts at each vertex is zero. -/
def cycleSpace {D : Type*} [Fintype D] [DecidableEq D] (rev next : Equiv.Perm D) :
    Submodule (ZMod 2) (D → ZMod 2) :=
  LinearMap.ker (LinearMap.pi fun d : D =>
      (LinearMap.proj (R := ZMod 2) (φ := fun _ : D => ZMod 2) (rev d) -
        LinearMap.proj (R := ZMod 2) (φ := fun _ : D => ZMod 2) d)) ⊓
  LinearMap.ker (LinearMap.pi fun d0 : D =>
      ∑ d ∈ univ.filter (fun d => next.SameCycle d0 d),
        LinearMap.proj (R := ZMod 2) (φ := fun _ : D => ZMod 2) d)

/-- The boundary of the face through `d0`: each edge counted with the number of
its darts on that face, modulo 2. -/
def faceBoundary {D : Type*} [Fintype D] [DecidableEq D] (rev next : Equiv.Perm D)
    (d0 : D) : D → ZMod 2 :=
  fun d => (if (next * rev).SameCycle d0 d then 1 else 0) +
    (if (next * rev).SameCycle d0 (rev d) then 1 else 0)

/-- The boundary space, spanned by the face boundaries. -/
def boundarySpace {D : Type*} [Fintype D] [DecidableEq D] (rev next : Equiv.Perm D) :
    Submodule (ZMod 2) (D → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (faceBoundary rev next))

theorem main :
    (∀ {D : Type*} (rev next : Equiv.Perm D), (∀ d, rev (rev d) = d) →
      (BipartiteDual rev next ↔
        ∃ outgoing : D → Bool, (∀ d, outgoing (rev d) = !(outgoing d)) ∧
          (∀ d, outgoing (next d) = !(outgoing d)))) ∧
    (∀ {D : Type} [Fintype D] [DecidableEq D] (rev next : Equiv.Perm D),
      (∀ d, rev (rev d) = d) → (∀ d, rev d ≠ d) → Nonempty D → MapConnected rev next →
      ∀ {I : Type} (c : I → D → ZMod 2),
        Submodule.span (ZMod 2) (Set.range c) ⊔ boundarySpace rev (next * rev) =
          cycleSpace rev (next * rev) →
        (BipartiteDual rev next ↔
          Eulerian next ∧ ∀ i, 4 ∣ (univ.filter (fun d => c i d = 1)).card)) ∧
    (∀ {D : Type} [Fintype D] [DecidableEq D] (rev next : Equiv.Perm D),
      (∀ d, rev (rev d) = d) → (∀ d, rev d ≠ d) → Nonempty D → MapConnected rev next →
      ∀ g : ℕ, Nat.card (Vert next) + Nat.card (Face rev next) + 2 * g =
          Nat.card (Edge rev) + 2 →
        ∃ c : Fin (2 * g) → D → ZMod 2,
          Submodule.span (ZMod 2) (Set.range c) ⊔ boundarySpace rev (next * rev) =
            cycleSpace rev (next * rev)) ∧
    (∀ {D : Type} [Finite D] (rev next : Equiv.Perm D),
      (∀ d, rev (rev d) = d) → (∀ d, rev d ≠ d) → MapConnected rev next →
      Nat.card (Vert next) + Nat.card (Face rev next) = Nat.card (Edge rev) + 2 →
      (Eulerian next ↔ BipartiteDual rev next)) ∧
    (∀ {D V : Type} [Finite D] (rev : Equiv.Perm D) (vert : D → V),
      (∀ d, rev (rev d) = d) → (∀ d, rev d ≠ d) →
      ((∀ v, Even (Nat.card {d // vert d = v})) ↔
        ∃ next : Equiv.Perm D, (∀ d, vert (next d) = vert d) ∧
          (∀ d d', vert d = vert d' → next.SameCycle d d') ∧ BipartiteDual rev next)) := by
  sorry

end OMA.S_mo_445347_c2
