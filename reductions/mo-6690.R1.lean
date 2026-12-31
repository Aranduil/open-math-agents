import OMAStatements.S_mo_6690

-- Reduction mo-6690.R1 of What is known about polyhedra nets that allow overlapping?
-- Credit: @adavidzh

namespace OMA.R_mo_6690_R1
open OMA.S_mo_6690

/-- First half. -/
def H1 : Prop :=
  ∀ (S : Finset Space), S.Nonempty → (interior (convexHull ℝ (S : Set Space))).Nonempty →
    ∃ U : EdgeUnfolding (convexHull ℝ (S : Set Space)), ∀ p : Plane, thickness U p ≤ 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (S : Finset Space), ¬ S.Nonempty → (interior (convexHull ℝ (S : Set Space))).Nonempty →
    ∃ U : EdgeUnfolding (convexHull ℝ (S : Set Space)), ∀ p : Plane, thickness U p ≤ 2

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_6690.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro S
  by_cases hc : S.Nonempty
  · exact @h1 S hc
  · exact @h2 S hc

end OMA.R_mo_6690_R1
