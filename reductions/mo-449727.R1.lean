import OMAStatements.S_mo_449727

-- Reduction mo-449727.R1 of Extending Gromov's inequality
-- Credit: @adavidzh

namespace OMA.R_mo_449727_R1
open OMA.S_mo_449727
open Set MeasureTheory
open scoped ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ), a % 2 = 0 → ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
        [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
        (A : Charts (2 * a + 2) M) (g : Tensor (2 * a + 2) M)
        (μ : Measure M) [IsFiniteMeasure μ],
        SmoothMetric A g → VolumeMeasure A g μ → TwoEssential M a →
          stableTwoSystole A g ^ (a + 1) ≤ C * μ.real univ

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ), a % 2 ≠ 0 → ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
        [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
        (A : Charts (2 * a + 2) M) (g : Tensor (2 * a + 2) M)
        (μ : Measure M) [IsFiniteMeasure μ],
        SmoothMetric A g → VolumeMeasure A g μ → TwoEssential M a →
          stableTwoSystole A g ^ (a + 1) ≤ C * μ.real univ

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_449727.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : a % 2 = 0
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_mo_449727_R1
