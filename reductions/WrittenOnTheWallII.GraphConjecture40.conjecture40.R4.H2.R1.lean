import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R4

-- Reduction WrittenOnTheWallII.GraphConjecture40.conjecture40.R4.H2.R1 of step WrittenOnTheWallII.GraphConjecture40.conjecture40.R4.H2
-- Credit: @s618392

/-!
# Split of the open step by the existence of a cycle factor

Let `D` be a loopless digraph on `V` and `B(D)` the bipartite graph on `V ⊕ V` with an edge between
`inl u` and `inr v` when `u = v` or `u → v`. The step says: if `|V| > 6` and every induced forest
of `B(D)` has at most `|V| + 1` vertices, then `D` has a directed Hamiltonian path.

A cycle factor of `D` is an injective map `σ : V → V` with `v → σ v` for every `v` (a spanning
union of disjoint directed cycles; it has no fixed points because `D` is loopless).

- `H1`: the case where `D` has no cycle factor. This case holds for a simple reason. By Hall's
  theorem some set `S` has fewer out-neighbours `N(S)` than elements. Then the left copies of `S`
  together with the right copies of the vertices outside `N(S)` induce a matching, with at least
  `|V| + 1` vertices, and one more vertex added to it still gives a forest. So the hypothesis
  `f(B(D)) ≤ |V| + 1` fails and `H1` is vacuously true.
- `H2`: the case where `D` has a cycle factor. This is the open core of the step.

`main` is a case split.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R4_H2_R1

/-- The case of digraphs without a cycle factor. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj],
    (∀ v, ¬ adj v v) →
    6 < Fintype.card V →
    (¬ ∃ σ : V → V, Function.Injective σ ∧ ∀ v, adj v (σ v)) →
    (SimpleGraph.fromRel (fun x y : V ⊕ V =>
      ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize ≤
      Fintype.card V + 1 →
    ∃ P : List V, P.Nodup ∧ P.IsChain adj ∧ ∀ v, v ∈ P

/-- The case of digraphs with a cycle factor. This is the open case. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj],
    (∀ v, ¬ adj v v) →
    6 < Fintype.card V →
    (∃ σ : V → V, Function.Injective σ ∧ ∀ v, adj v (σ v)) →
    (SimpleGraph.fromRel (fun x y : V ⊕ V =>
      ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize ≤
      Fintype.card V + 1 →
    ∃ P : List V, P.Nodup ∧ P.IsChain adj ∧ ∀ v, v ∈ P

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R4.H2 := by
  intro h1 h2 V _ _ adj _ hloop hn hf
  by_cases hσ : ∃ σ : V → V, Function.Injective σ ∧ ∀ v, adj v (σ v)
  · exact h2 V adj hloop hn hσ hf
  · exact h1 V adj hloop hn hσ hf

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R4_H2_R1
