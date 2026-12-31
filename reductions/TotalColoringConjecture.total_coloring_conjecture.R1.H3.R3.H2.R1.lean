import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R3

-- Reduction TotalColoringConjecture.total_coloring_conjecture.R1.H3.R3.H2.R1 of step TotalColoringConjecture.total_coloring_conjecture.R1.H3.R3.H2
-- Credit: @adavidzh


namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R3_H2_R1

open SimpleGraph Finset
open OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R3

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ), Nonempty V → 6 ≤ D → G.maxDegree ≤ D →
    (∀ u, G.degree u = 0 ∨ D + 2 ≤ 2 * G.degree u) →
    G.TotalColorable (D + 2)

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ), ¬ Nonempty V → 6 ≤ D → G.maxDegree ≤ D →
    (∀ u, G.degree u = 0 ∨ D + 2 ≤ 2 * G.degree u) →
    G.TotalColorable (D + 2)

theorem main : H1 → H2 →
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G _inst4 D
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 G _inst4 D hc
  · exact @h2 V _inst1 _inst2 G _inst4 D hc

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R3_H2_R1
