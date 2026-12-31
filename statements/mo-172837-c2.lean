-- corrects: mo-172837
import Mathlib

/-!
# Matrix-Forest and All-Cofactors Theorem for `L(G) + D`

Source: https://mathoverflow.net/questions/172837
Credit: @SultanovIlnur

The question recalls that every cofactor of the Laplacian matrix `L(G)` of an undirected graph `G`
equals the number of spanning trees of `G`, and asks how the cofactors change when a diagonal matrix
`D = diag(d)` is added to `L(G)`.

The former edition (`mo-172837`) only computed the `(0, 0)` cofactor of a fixed 3-vertex weighted
path, omitting general graphs, arbitrary vertex counts, and general cofactors `(i, j)`.

Here we formalize the exact general Matrix-Forest Theorem for every finite simple graph `G` on
`Fin n` and every diagonal perturbation `d : Fin n → ℝ`:
1. `det (L(G) + diag(d))` equals the sum over all rooted spanning forests `(F, R)` of `G`
   (acyclic subgraphs `F ≤ G` together with a set `R` containing exactly one root vertex in every
   connected component of `F`) of `∏ r ∈ R, d r`.
2. Every `(i, j)` cofactor `(L(G) + diag(d)).adjugate i j` equals the sum over all acyclic
   subgraphs `F ≤ G` in which `i` and `j` lie in the same connected component and all root sets
   `R` containing zero vertices in the component of `i` and exactly one root vertex in every other
   connected component of `F`, of `∏ r ∈ R, d r`.
   (Setting `d = 0` immediately recovers Kirchhoff's Matrix-Tree Theorem: only single-component
   spanning trees with `R = ∅` contribute, so every cofactor equals the number of spanning trees.)
-/

namespace OMA.S_mo_172837_c2

open scoped BigOperators Classical

/-- A rooted spanning forest `(F, R)` of `G`: `F` is an acyclic subgraph of `G`, and `R` contains
exactly one vertex in every connected component of `F`. -/
def IsRootedForest {n : ℕ} (G : SimpleGraph (Fin n)) (F : SimpleGraph (Fin n))
    (R : Finset (Fin n)) : Prop :=
  F ≤ G ∧ F.IsAcyclic ∧
    ∀ c : F.ConnectedComponent, (Finset.univ.filter fun v => v ∈ R ∧ F.connectedComponentMk v = c).card = 1

/-- A two-point rooted spanning forest `(F, R)` of `G` for vertices `i, j`: `F` is an acyclic
subgraph of `G` in which `i` and `j` are connected, and `R` contains no vertex in the component
of `i` and exactly one vertex in every other connected component of `F`. -/
def IsTwoPointForest {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) (F : SimpleGraph (Fin n))
    (R : Finset (Fin n)) : Prop :=
  F ≤ G ∧ F.IsAcyclic ∧ F.Reachable i j ∧
    ∀ c : F.ConnectedComponent,
      (Finset.univ.filter fun v => v ∈ R ∧ F.connectedComponentMk v = c).card =
        if c = F.connectedComponentMk i then 0 else 1

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : Fin n → ℝ),
    let M : Matrix (Fin n) (Fin n) ℝ := G.lapMatrix ℝ + Matrix.diagonal d
    (M.det =
      ∑ p ∈ (Finset.univ : Finset (SimpleGraph (Fin n) × Finset (Fin n))).filter
        (fun p => IsRootedForest G p.1 p.2), ∏ r ∈ p.2, d r) ∧
    (∀ i j : Fin n,
      M.adjugate i j =
        ∑ p ∈ (Finset.univ : Finset (SimpleGraph (Fin n) × Finset (Fin n))).filter
          (fun p => IsTwoPointForest G i j p.1 p.2), ∏ r ∈ p.2, d r) := by
  sorry

end OMA.S_mo_172837_c2
