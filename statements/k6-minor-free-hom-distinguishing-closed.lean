import Mathlib

/-!
# Is the class of K₆-minor-free graphs homomorphism-distinguishing closed?

Source: D. E. Roberson, Oddomorphisms and homomorphism indistinguishability over graphs of bounded
degree, https://arxiv.org/abs/2206.10321; https://arxiv.org/abs/2612.30944.
Problem: https://lefttosolve.com/cs/p/k6-minor-free-hom-distinguishing-closed
Credit: @nlhoahiep

Let `C` be the class of graphs with no `K₆` minor. Prove that for every finite graph `F` that has a
`K₆` minor there are graphs `G` and `H` with `hom(F', G) = hom(F', H)` for every `F'` in `C` but
`hom(F, G) ≠ hom(F, H)`.

Conventions:
* All graphs are finite, undirected and simple (no loops, no parallel edges), as in the source.
  Every finite graph is isomorphic to one on `Fin n`, and minors and homomorphism counts do not
  change under isomorphism.
* `HasK6Minor F`: there are six pairwise disjoint vertex sets, each inducing a connected (in
  particular nonempty) subgraph of `F`, with an edge of `F` between any two of them.
* `hom F G` is the number of graph homomorphisms, that is of maps on vertices that send adjacent
  vertices to adjacent vertices.
* `G` and `H` may depend on `F` but not on `F'`.
* `main` states that the class is closed. Its negation answers the question too.
-/

namespace OMA.S_k6_minor_free_hom_distinguishing_closed

/-- `F` has the complete graph on six vertices as a minor, given by its six branch sets. -/
def HasK6Minor {n : ℕ} (F : SimpleGraph (Fin n)) : Prop :=
  ∃ B : Fin 6 → Set (Fin n),
    (∀ i, (F.induce (B i)).Connected) ∧
      ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ ∃ u ∈ B i, ∃ v ∈ B j, F.Adj u v

/-- The number of homomorphisms from `F` to `G`. -/
noncomputable def hom {n m : ℕ} (F : SimpleGraph (Fin n)) (G : SimpleGraph (Fin m)) : ℕ :=
  Nat.card (F →g G)

/-- Every graph `F` with a `K₆` minor is distinguished: some `G` and `H` have the same number of
homomorphisms from every graph without a `K₆` minor, but not from `F`. (A proof of the negation
answers the question too.) -/
theorem main : ∀ (n : ℕ) (F : SimpleGraph (Fin n)), HasK6Minor F →
    ∃ (a b : ℕ) (G : SimpleGraph (Fin a)) (H : SimpleGraph (Fin b)),
      (∀ (m : ℕ) (F' : SimpleGraph (Fin m)), ¬ HasK6Minor F' → hom F' G = hom F' H) ∧
        hom F G ≠ hom F H := by
  sorry

end OMA.S_k6_minor_free_hom_distinguishing_closed
