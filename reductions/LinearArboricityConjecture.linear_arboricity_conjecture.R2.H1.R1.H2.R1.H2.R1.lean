import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1

-- Reduction LinearArboricityConjecture.linear_arboricity_conjecture.R2.H1.R1.H2.R1.H2.R1 of step LinearArboricityConjecture.linear_arboricity_conjecture.R2.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H2_R1

open LinearArboricityConjecture SimpleGraph
open OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (Vertex : Type) [Fintype Vertex] (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] (half : ℕ), Nonempty Vertex → 2 ≤ half → 2 * (half + 1) < Fintype.card Vertex → graph.Connected → ¬ graph.IsBipartite →
    (∀ vertex, graph.degree vertex = 2 * half) → HasLinearForestDecomposition graph (half + 1)

/-- Second half. -/
def H2 : Prop :=
  ∀ (Vertex : Type) [Fintype Vertex] (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] (half : ℕ), ¬ Nonempty Vertex → 2 ≤ half → 2 * (half + 1) < Fintype.card Vertex → graph.Connected → ¬ graph.IsBipartite →
    (∀ vertex, graph.degree vertex = 2 * half) → HasLinearForestDecomposition graph (half + 1)

theorem main : H1 → H2 →
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro Vertex _inst1 graph _inst3 half
  by_cases hc : Nonempty Vertex
  · exact @h1 Vertex _inst1 graph _inst3 half hc
  · exact @h2 Vertex _inst1 graph _inst3 half hc

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H2_R1
