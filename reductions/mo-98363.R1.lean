import OMAStatements.S_mo_98363

-- Reduction mo-98363.R1 of Universal exotic $R^4$
-- Credit: @adavidzh

namespace OMA.R_mo_98363_R1
open OMA.S_mo_98363
open TopologicalSpace
open scoped Manifold ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (R : Type) [TopologicalSpace R] [ChartedSpace E4 R], Nonempty R → UniversalExotic R →
    ∃ (M : Type) (_top : TopologicalSpace M) (_charts : ChartedSpace E3 M),
      letI : ChartedSpace E4 (M × ℝ) := prodChartedSpace E3 M ℝ ℝ
      T2Space M ∧ SecondCountableTopology M ∧ ConnectedSpace M ∧
      ¬ CompactSpace M ∧ IsManifold 𝓘(ℝ, E3) ∞ M ∧ OrientedAtlas M ∧
      Embeds R (M × ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (R : Type) [TopologicalSpace R] [ChartedSpace E4 R], ¬ Nonempty R → UniversalExotic R →
    ∃ (M : Type) (_top : TopologicalSpace M) (_charts : ChartedSpace E3 M),
      letI : ChartedSpace E4 (M × ℝ) := prodChartedSpace E3 M ℝ ℝ
      T2Space M ∧ SecondCountableTopology M ∧ ConnectedSpace M ∧
      ¬ CompactSpace M ∧ IsManifold 𝓘(ℝ, E3) ∞ M ∧ OrientedAtlas M ∧
      Embeds R (M × ℝ)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_98363.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro R _inst1 _inst2
  by_cases hc : Nonempty R
  · exact @h1 R _inst1 _inst2 hc
  · exact @h2 R _inst1 _inst2 hc

end OMA.R_mo_98363_R1
