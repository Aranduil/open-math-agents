-- corrects: arxiv-2003.14233
import Mathlib

/-!
# Zaker's conjecture: the Grundy number of b-monotone graphs is bounded by the b-chromatic number

Source: https://arxiv.org/abs/2003.14233

Manouchehr Zaker, *A note concerning the Grundy and b-chromatic number of graphs*,
the conjecture on b-monotone graphs: there is a function `f` such that
`Γ(G) ≤ f (b(G))` for every b-monotone graph `G`.

* `Γ(G)`, the Grundy (First-Fit) number, is the largest `k` such that `G` has a partition into
  `k` nonempty independent classes in which every vertex has a neighbour in each earlier class.
* `b(G)`, the b-chromatic number, is the largest `k` such that `G` has a proper colouring with
  `k` colours in which every class contains a vertex having a neighbour in every other class.
* `G` is b-monotone if `b(H) ≤ b(G)` for every induced subgraph `H` of `G`.

Only special cases were published (trees, `K_{t,t}`-free and `K_{2,t}`-free graphs). The `<` in the
paper's introduction, `b(H) < b(G)`, is read as `≤`, as in its Section 2.

The parent `arxiv-2003.14233` only states a sequential reformulation of being bounded, for two
arbitrary natural-valued functions, and does not mention graphs.
-/

namespace OMA.S_arxiv_2003_14233_c2

universe u

/-- A proper colouring with colours `0, …, k - 1`, all of them used, in which every vertex has a
neighbour of each smaller colour. -/
def IsGrundyColoring {V : Type u} {G : SimpleGraph V} {k : ℕ} (c : G.Coloring (Fin k)) : Prop :=
  Function.Surjective c ∧ ∀ v : V, ∀ i : Fin k, i < c v → ∃ w : V, G.Adj v w ∧ c w = i

/-- A proper colouring with `k` colours in which every colour class contains a vertex that has a
neighbour in every other colour class. -/
def IsBColoring {V : Type u} {G : SimpleGraph V} {k : ℕ} (c : G.Coloring (Fin k)) : Prop :=
  ∀ i : Fin k, ∃ v : V, c v = i ∧ ∀ j : Fin k, j ≠ i → ∃ w : V, G.Adj v w ∧ c w = j

/-- The Grundy number `Γ(G)`. -/
noncomputable def grundyNumber {V : Type u} (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ c : G.Coloring (Fin k), IsGrundyColoring c}

/-- The b-chromatic number `b(G)`. -/
noncomputable def bChromaticNumber {V : Type u} (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ c : G.Coloring (Fin k), IsBColoring c}

/-- `G` is b-monotone: no induced subgraph has a larger b-chromatic number. -/
def BMonotone {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ s : Set V, bChromaticNumber (G.induce s) ≤ bChromaticNumber G

/-- **Zaker's conjecture.** The finite b-monotone graphs are `(Γ, b)`-bounded. -/
theorem main : ∃ f : ℕ → ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
    BMonotone G → grundyNumber G ≤ f (bChromaticNumber G) := by
  sorry

end OMA.S_arxiv_2003_14233_c2
