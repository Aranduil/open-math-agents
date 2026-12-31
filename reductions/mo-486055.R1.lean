import OMAStatements.S_mo_486055

-- Reduction mo-486055.R1 of A Borel-measurable function defined on a perfect measure space is Bochner-measurable?
-- Credit: @adavidzh

namespace OMA.R_mo_486055_R1
open OMA.S_mo_486055
open MeasureTheory

/-- First half. -/
def H1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), Nonempty Ω → IsPerfect μ →
      ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        [MeasurableSpace Y] [BorelSpace Y] (f : Ω → Y),
        Measurable f → AEStronglyMeasurable f μ

/-- Second half. -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), ¬ Nonempty Ω → IsPerfect μ →
      ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        [MeasurableSpace Y] [BorelSpace Y] (f : Ω → Y),
        Measurable f → AEStronglyMeasurable f μ

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_486055.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro Ω _inst1 μ
  by_cases hc : Nonempty Ω
  · exact @h1 Ω _inst1 μ hc
  · exact @h2 Ω _inst1 μ hc

end OMA.R_mo_486055_R1
