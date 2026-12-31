import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1

-- Reduction LinearArboricityConjecture.linear_arboricity_conjecture.R3.H2.R1.H3.R1 of step LinearArboricityConjecture.linear_arboricity_conjecture.R3.H2.R1.H3
-- Credit: @adavidzh


namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1_H3_R1

open SimpleGraph LinearArboricityConjecture
open OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ), Nonempty V → ¬ G.IsAcyclic → (∀ x, (G.neighborSet x).ncard < 2 * k) →
    (∀ u v, G.Adj u v → 2 * k + 2 ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard) →
    (∀ u v, G.Adj u v → ¬ G.IsBridge s(u, v)) →
    (∀ F : SimpleGraph V, F < G → HasLinearForestDecomposition F k) →
    HasLinearForestDecomposition G k

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ), ¬ Nonempty V → ¬ G.IsAcyclic → (∀ x, (G.neighborSet x).ncard < 2 * k) →
    (∀ u v, G.Adj u v → 2 * k + 2 ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard) →
    (∀ u v, G.Adj u v → ¬ G.IsBridge s(u, v)) →
    (∀ F : SimpleGraph V, F < G → HasLinearForestDecomposition F k) →
    HasLinearForestDecomposition G k

theorem main : H1 → H2 →
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G k
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G k hc
  · exact @h2 V _inst1 G k hc

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1_H3_R1
