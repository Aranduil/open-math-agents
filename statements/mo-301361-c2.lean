-- corrects: mo-301361
import Mathlib

/-!
# det(∂₂ᵀ ∂₂) = m² · k(G) for a 2-complex with H̃₂ = 0 and H̃₁ = Z/m

Source: https://mathoverflow.net/questions/301361
Credit: @pankajarm

The question: let `G` be a finite connected graph and `K` a 2-dimensional complex with
1-skeleton `K^(1) = G`, reduced simplicial homology `H̃₂(K) = 0` and `H̃₁(K) = Z_m`. Show that
`det(∂₂ᵀ ∂₂) = m² · k(G)`, where `k(G)` is the number of spanning trees of `G`. The asker does
not see where to start.

Stated here: exactly this identity, for every such complex.

Formalization. The vertices are `Fin n` and `G` is a simple graph on them. The complex is
simplicial: its edges are all edges of `G` and its 2-simplices are a finite set `K` of triangles
of `G`. Simplices are oriented by the order of `Fin n`: `Edge G` is the type of pairs `(i, j)`
with `i < j` adjacent, and `Tri G` the type of triples `(i, j, k)` with `i < j < k` pairwise
adjacent. The boundary matrices are the usual ones,
`∂₁ (i, j) = [j] - [i]` and `∂₂ (i, j, k) = (j, k) - (i, k) + (i, j)`,
written as `bd1 G` (rows: vertices, columns: edges) and `bd2 G K` (rows: edges, columns: the
triangles in `K`). `H̃₂(K) = 0` says that `∂₂` is injective on integer chains.
`H̃₁(K) = ker ∂₁ / im ∂₂`, formed as the quotient of the submodule `cycles G` by the part of
`boundaries G K` inside it (all of it, since `∂₁ ∂₂ = 0`), is assumed isomorphic as a group to
`ZMod m` with `m ≥ 1`. Connectedness of `G` is `H̃₀ = 0`. The number of spanning trees is the
number of subgraphs `H ≤ G` on the same vertex set that are trees.

Earlier work: the answer on the page (not accepted) derives the identity from Proposition 4.10
and Remark 4.17 of Duval, Klivans and Martin, Cuts and flows of cell complexes, which give
`det(∂₂ᵀ ∂₂)` as a sum of squared torsion orders over relatively acyclic subcomplexes. The
proof here is self-contained: a Cauchy-Binet expansion over choices of edges, and for each
choice the minor is `± m` when the remaining edges form a spanning tree and `0` otherwise.

Earlier edition (statements/mo-301361.lean, proved on upstream main by @faddat, pull request
210529): it computed one example only (the filled triangle, determinant 3, three
spanning trees) and said that homology and the general identity were not formalized.
-/

namespace OMA.S_mo_301361_c2

/-- The edges of `G`, each written with its smaller vertex first. -/
abbrev Edge {n : ℕ} (G : SimpleGraph (Fin n)) : Type :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ G.Adj p.1 p.2}

/-- The triangles of `G`, each written with its vertices in increasing order. -/
abbrev Tri {n : ℕ} (G : SimpleGraph (Fin n)) : Type :=
  {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2}

/-- There are finitely many edges. -/
noncomputable instance {n : ℕ} (G : SimpleGraph (Fin n)) : Fintype (Edge G) := Fintype.ofFinite _

/-- The boundary matrix `∂₁`: the column of the edge `(i, j)` is `[j] - [i]`. -/
def bd1 {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Edge G) ℤ :=
  fun v e => (if v = e.1.2 then 1 else 0) - (if v = e.1.1 then 1 else 0)

/-- The boundary matrix `∂₂` of the complex with triangle set `K`: the column of the triangle
`(i, j, k)` is `(j, k) - (i, k) + (i, j)`. -/
def bd2 {n : ℕ} (G : SimpleGraph (Fin n)) (K : Finset (Tri G)) : Matrix (Edge G) K ℤ :=
  fun e t =>
    (if e.1 = ((t.1.1.2).1, (t.1.1.2).2) then 1 else 0)
      - (if e.1 = (t.1.1.1, (t.1.1.2).2) then 1 else 0)
      + (if e.1 = (t.1.1.1, (t.1.1.2).1) then 1 else 0)

/-- The 1-cycles: the kernel of `∂₁`. -/
noncomputable def cycles {n : ℕ} (G : SimpleGraph (Fin n)) : Submodule ℤ (Edge G → ℤ) :=
  LinearMap.ker (bd1 G).mulVecLin

/-- The 1-boundaries: the image of `∂₂`. -/
noncomputable def boundaries {n : ℕ} (G : SimpleGraph (Fin n)) (K : Finset (Tri G)) :
    Submodule ℤ (Edge G → ℤ) :=
  LinearMap.range (bd2 G K).mulVecLin

/-- If `G` is connected, `∂₂` is injective and `ker ∂₁ / im ∂₂` is cyclic of order `m`, then
`det(∂₂ᵀ ∂₂) = m² · (number of spanning trees of G)`. -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (K : Finset (Tri G)) (m : ℕ),
    G.Connected → 0 < m →
    (∀ c : K → ℤ, (bd2 G K).mulVec c = 0 → c = 0) →
    Nonempty ((cycles G ⧸ (boundaries G K).submoduleOf (cycles G)) ≃+ ZMod m) →
    ((bd2 G K).transpose * bd2 G K).det
      = (m : ℤ) ^ 2 * (Nat.card {H : SimpleGraph (Fin n) // H ≤ G ∧ H.IsTree} : ℤ) := by
  sorry

end OMA.S_mo_301361_c2
