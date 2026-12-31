import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R2

/-!
A split of the subcubic step by the number of vertices of degree two. It proves
nothing by itself.
-/

open SimpleGraph

namespace OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R2_H1_R1

open scoped Classical in
/-- The step for paths and for trees with at least 65 b + 28 vertices of degree two,
where b is the number of vertices of degree three. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : V, ∀ u v : V, T.Adj u v → u = c ∨ v = c) → T.maxDegree ≤ 3 →
    ((Finset.univ.filter fun v => T.degree v = 3).card = 0 ∨
      65 * (Finset.univ.filter fun v => T.degree v = 3).card + 28 ≤
        (Finset.univ.filter fun v => T.degree v = 2).card) →
      ∃ D : Digraph V, D.IsOrientation T ∧
        ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W) [DecidableRel G.Adj],
          G.IsTournament →
          (∃ w, Fintype.card W < 2 * (Finset.univ.filter (fun z => G.Adj z w)).card ∨
                Fintype.card W < 2 * (Finset.univ.filter (fun z => G.Adj w z)).card) →
          Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

open scoped Classical in
/-- The step for all other trees of maximum degree three. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : V, ∀ u v : V, T.Adj u v → u = c ∨ v = c) → T.maxDegree ≤ 3 →
    (¬ ((Finset.univ.filter fun v => T.degree v = 3).card = 0 ∨
      65 * (Finset.univ.filter fun v => T.degree v = 3).card + 28 ≤
        (Finset.univ.filter fun v => T.degree v = 2).card)) →
      ∃ D : Digraph V, D.IsOrientation T ∧
        ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W) [DecidableRel G.Adj],
          G.IsTournament →
          (∃ w, Fintype.card W < 2 * (Finset.univ.filter (fun z => G.Adj z w)).card ∨
                Fintype.card W < 2 * (Finset.univ.filter (fun z => G.Adj w z)).card) →
          Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

/-- The step follows from the two cases. -/
theorem main : H1 → H2 → OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R2.H1 := by
  intro ha hb V _ _ T _ ht hs hd
  by_cases h : ((Finset.univ.filter fun v => T.degree v = 3).card = 0 ∨
      65 * (Finset.univ.filter fun v => T.degree v = 3).card + 28 ≤
        (Finset.univ.filter fun v => T.degree v = 2).card)
  · exact ha T ht hs hd h
  · exact hb T ht hs hd h

end OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R2_H1_R1
