import OMAStatements.S_mo_230288

-- Reduction mo-230288.R1 of Is the Flajolet-Martin constant irrational? Is it transcendental?
-- Credit: @adavidzh

namespace OMA.R_mo_230288_R1
open OMA.S_mo_230288
open Filter
open scoped BigOperators Topology

/-- First half. -/
def H1 : Prop :=
  ∃ (α : ℝ), α ≤ 1 ∧ Tendsto partialProduct atTop (𝓝 α) ∧
      Irrational α ∧ Transcendental ℚ α

/-- Second half. -/
def H2 : Prop :=
  ∃ (α : ℝ), ¬ α ≤ 1 ∧ Tendsto partialProduct atTop (𝓝 α) ∧
      Irrational α ∧ Transcendental ℚ α

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_230288.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨α, _hc, hrest⟩
  exact ⟨α, hrest⟩

end OMA.R_mo_230288_R1
