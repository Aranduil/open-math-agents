import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R1

-- Reduction SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R1.H2.R1.H2.R1 of step SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R1_H2_R1

open SimpleGraph Digraph Finset
open scoped Classical
open OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], Nonempty V → T.IsTree → 5 ≤ Fintype.card V →
    (¬ ∃ c : V, ∀ u v : V, T.Adj u v → u = c ∨ v = c) →
    (¬ ∃ c₁ c₂ : V, T.Adj c₁ c₂ ∧ ∀ u v : V, T.Adj u v → u = c₁ ∨ v = c₁ ∨ u = c₂ ∨ v = c₂) →
    (∀ a b c : V, a ≠ b → (∀ x, T.Adj a x ↔ x = c) → ¬ (∀ x, T.Adj b x ↔ x = c)) →
    ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W) [DecidableRel G.Adj],
        G.IsTournament → Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], ¬ Nonempty V → T.IsTree → 5 ≤ Fintype.card V →
    (¬ ∃ c : V, ∀ u v : V, T.Adj u v → u = c ∨ v = c) →
    (¬ ∃ c₁ c₂ : V, T.Adj c₁ c₂ ∧ ∀ u v : V, T.Adj u v → u = c₁ ∨ v = c₁ ∨ u = c₂ ∨ v = c₂) →
    (∀ a b c : V, a ≠ b → (∀ x, T.Adj a x ↔ x = c) → ¬ (∀ x, T.Adj b x ↔ x = c)) →
    ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W) [DecidableRel G.Adj],
        G.IsTournament → Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

theorem main : H1 → H2 →
    OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 T _inst4
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 T _inst4 hc
  · exact @h2 V _inst1 _inst2 T _inst4 hc

end OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R1_H2_R1
