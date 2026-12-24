import Mathlib

/-!
# Homomorphism-distinguishing closure of K₆-minor-free graphs

Source: https://arxiv.org/html/2612.30944
Credit: @sbkoth

Open problem: is the class `C` of finite simple graphs with no `K₆` minor
homomorphism-distinguishing closed? That is, for every finite simple graph `F` that contains
a `K₆` minor, do there exist finite simple graphs `G` and `H` such that
`hom(F', G) = hom(F', H)` for every `K₆`-minor-free finite simple graph `F'`, while
`hom(F, G) ≠ hom(F, H)`?

Conventions:
* Finite simple graphs are modeled as `SimpleGraph (Fin n)` (covering all finite simple
  graphs up to isomorphism, including empty and disconnected graphs).
* `HasK6Minor G` is defined via a `K₆` model: six pairwise disjoint nonempty vertex
  subsets (`branch : Fin 6 → Finset (Fin n)`), each inducing a connected subgraph of `G`,
  with at least one edge between every pair of distinct branch sets.
* `homCount F G := Nat.card (F →g G)` counts Mathlib `SimpleGraph.Hom` homomorphisms from
  `F` to `G`.
* `main` states the affirmative answer. (A proof of either `main` or its negation resolves
  the problem.)
-/

namespace OMA.S_k6_minor_free_hom_distinguishing_closed

/-- A finite simple graph `G` on `Fin n` has a `K₆` minor iff it admits six pairwise
disjoint connected branch sets with an edge between every distinct pair. -/
def HasK6Minor {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ branch : Fin 6 → Finset (Fin n),
    (∀ i : Fin 6, (G.induce (branch i : Set (Fin n))).Connected) ∧
    (∀ i j : Fin 6, i ≠ j → Disjoint (branch i) (branch j)) ∧
    (∀ i j : Fin 6, i ≠ j → ∃ u ∈ branch i, ∃ v ∈ branch j, G.Adj u v)

/-- Number of graph homomorphisms from `F` to `G`. -/
noncomputable def homCount {m n : ℕ} (F : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card (F →g G)

/-- Is the class of `K₆`-minor-free finite simple graphs homomorphism-distinguishing closed?
(A proof of either this statement or its negation resolves the problem.) -/
theorem main :
    ∀ (n : ℕ) (F : SimpleGraph (Fin n)),
      HasK6Minor F →
      ∃ (g h : ℕ) (G : SimpleGraph (Fin g)) (H : SimpleGraph (Fin h)),
        (∀ (m : ℕ) (F' : SimpleGraph (Fin m)),
          ¬ HasK6Minor F' → homCount F' G = homCount F' H) ∧
        homCount F G ≠ homCount F H := by
  sorry

end OMA.S_k6_minor_free_hom_distinguishing_closed
