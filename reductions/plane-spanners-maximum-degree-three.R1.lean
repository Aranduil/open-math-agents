import OMAStatements.S_plane_spanners_maximum_degree_three

-- Reduction plane-spanners-maximum-degree-three.R1 of Universal constant stretch for plane spanners of maximum degree three
-- Credit: @adavidzh

namespace OMA.R_plane_spanners_maximum_degree_three_R1
open OMA.S_plane_spanners_maximum_degree_three

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℝ), C ≤ 1 ∧ ∀ P : Finset E, ∃ G : SimpleGraph P, IsPlane G ∧
    (∀ v, (G.neighborSet v).ncard ≤ 3) ∧
      ∀ u v : P, ∃ w : G.Walk u v, len w ≤ C * dist (u : E) v

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℝ), ¬ C ≤ 1 ∧ ∀ P : Finset E, ∃ G : SimpleGraph P, IsPlane G ∧
    (∀ v, (G.neighborSet v).ncard ≤ 3) ∧
      ∀ u v : P, ∃ w : G.Walk u v, len w ≤ C * dist (u : E) v

theorem main : H1 → H2 →
    type_of% @OMA.S_plane_spanners_maximum_degree_three.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_plane_spanners_maximum_degree_three_R1
