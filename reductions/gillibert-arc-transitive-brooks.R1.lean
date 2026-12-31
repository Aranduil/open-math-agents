import OMAStatements.S_gillibert_arc_transitive_brooks

-- Reduction gillibert-arc-transitive-brooks.R1 of Brooks minus one conjecture for arc-transitive graphs
-- Credit: @adavidzh

namespace OMA.R_gillibert_arc_transitive_brooks_R1
open OMA.S_gillibert_arc_transitive_brooks

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), Nonempty V → G.Connected → IsArcTransitive G → G.IsRegularOfDegree d → 4 ≤ d →
    ¬ Nonempty (G ≃g SimpleGraph.completeGraph (Fin (d + 1))) →
    ¬ Nonempty (G ≃g petersenGraph.lineGraph) →
    ¬ Nonempty (G ≃g circulant13) →
    G.chromaticNumber ≤ ((d - 1 : ℕ) : ℕ∞)

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), ¬ Nonempty V → G.Connected → IsArcTransitive G → G.IsRegularOfDegree d → 4 ≤ d →
    ¬ Nonempty (G ≃g SimpleGraph.completeGraph (Fin (d + 1))) →
    ¬ Nonempty (G ≃g petersenGraph.lineGraph) →
    ¬ Nonempty (G ≃g circulant13) →
    G.chromaticNumber ≤ ((d - 1 : ℕ) : ℕ∞)

theorem main : H1 → H2 →
    type_of% @OMA.S_gillibert_arc_transitive_brooks.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G _inst3 d
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G _inst3 d hc
  · exact @h2 V _inst1 G _inst3 d hc

end OMA.R_gillibert_arc_transitive_brooks_R1
