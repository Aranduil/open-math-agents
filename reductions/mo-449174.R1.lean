import OMAStatements.S_mo_449174

-- Reduction mo-449174.R1 of Cheeger constant and isoperimetric ratio
-- Credit: @adavidzh

namespace OMA.R_mo_449174_R1
open OMA.S_mo_449174
open Set MeasureTheory
open scoped ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (A : Charts 2 Sphere) (g : Tensor 2 Sphere) (μ : Measure Sphere) [IsFiniteMeasure μ], Nonempty (Charts 2 Sphere) → StandardCharts A → SmoothMetric A g → VolumeMeasure A g μ →
      ∀ (γ₀ : ℝ → Sphere) (U₀ V₀ : Set Sphere), Separating A γ₀ U₀ V₀ →
        (∀ (γ : ℝ → Sphere) (U V : Set Sphere), Separating A γ U V →
          lengthOf A g γ₀ / min (μ.real U₀) (μ.real V₀) ≤
            lengthOf A g γ / min (μ.real U) (μ.real V)) →
        (lengthOf A g γ₀) ^ 2 / (4 * Real.pi) *
          (1 / μ.real U₀ + 1 / μ.real V₀) ≤ 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (A : Charts 2 Sphere) (g : Tensor 2 Sphere) (μ : Measure Sphere) [IsFiniteMeasure μ], ¬ Nonempty (Charts 2 Sphere) → StandardCharts A → SmoothMetric A g → VolumeMeasure A g μ →
      ∀ (γ₀ : ℝ → Sphere) (U₀ V₀ : Set Sphere), Separating A γ₀ U₀ V₀ →
        (∀ (γ : ℝ → Sphere) (U V : Set Sphere), Separating A γ U V →
          lengthOf A g γ₀ / min (μ.real U₀) (μ.real V₀) ≤
            lengthOf A g γ / min (μ.real U) (μ.real V)) →
        (lengthOf A g γ₀) ^ 2 / (4 * Real.pi) *
          (1 / μ.real U₀ + 1 / μ.real V₀) ≤ 1

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_449174.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A g μ _inst3
  by_cases hc : Nonempty (Charts 2 Sphere)
  · exact @h1 A g μ _inst3 hc
  · exact @h2 A g μ _inst3 hc

end OMA.R_mo_449174_R1
