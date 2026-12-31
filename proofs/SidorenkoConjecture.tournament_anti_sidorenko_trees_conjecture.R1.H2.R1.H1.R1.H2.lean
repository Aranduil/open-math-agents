import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R1_H1_R1

-- Step SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R1.H2.R1.H1.R1
-- Credit: @doncan-orozco
-- H2 := ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], ¬ Nonempty V → T.IsTree → 5 ≤ Fintype.card V →     (¬ ∃ c : V, ∀ u v : V, T.Adj u v → u = c ∨ v = c) →     (¬ ∃ c₁ c₂ : V, T.Adj c₁ c₂ ∧ ∀ u v : V, T.Adj u v → u = c₁ ∨ v = c₁ ∨ u = c₂ ∨ v = c₂) →     (∃ a b c : V, a ≠ b ∧ (∀ x, T.Adj a x ↔ x = c) ∧ (∀ x, T.Adj b x ↔ x = c)) →     ∃ D : Digraph V, D.IsOrientation T ∧       ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W) [DecidableRel G.Adj],         G.IsTournament → Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

theorem OMA.solution : OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro V _ _ T _ hV _ h5
  exact absurd (Fintype.card_pos_iff.mp (by omega)) hV

