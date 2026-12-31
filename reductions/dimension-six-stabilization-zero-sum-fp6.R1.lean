import OMAStatements.S_dimension_six_stabilization_zero_sum_fp6

-- Reduction dimension-six-stabilization-zero-sum-fp6.R1 of Dimension-six stabilization of constant zero-sum sets over prime fields
-- Credit: @adavidzh

namespace OMA.R_dimension_six_stabilization_zero_sum_fp6_R1
open OMA.S_dimension_six_stabilization_zero_sum_fp6

/-- First half. -/
def H1 : Prop :=
  ∃ (p₀ : ℕ), p₀ % 2 = 0 ∧ ∀ p : ℕ, p.Prime → p₀ ≤ p → M p 6 = L 6

/-- Second half. -/
def H2 : Prop :=
  ∃ (p₀ : ℕ), p₀ % 2 ≠ 0 ∧ ∀ p : ℕ, p.Prime → p₀ ≤ p → M p 6 = L 6

theorem main : H1 → H2 →
    type_of% @OMA.S_dimension_six_stabilization_zero_sum_fp6.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨p₀, _hc, hrest⟩
  exact ⟨p₀, hrest⟩

end OMA.R_dimension_six_stabilization_zero_sum_fp6_R1
