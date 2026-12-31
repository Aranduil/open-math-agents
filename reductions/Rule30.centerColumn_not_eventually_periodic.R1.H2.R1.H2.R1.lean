import OMAReductions.R_Rule30_centerColumn_not_eventually_periodic_R1_H2_R1

-- Reduction Rule30.centerColumn_not_eventually_periodic.R1.H2.R1.H2.R1 of step Rule30.centerColumn_not_eventually_periodic.R1.H2.R1.H2
-- Credit: @adavidzh

open Rule30

namespace OMA.R_Rule30_centerColumn_not_eventually_periodic_R1_H2_R1_H2_R1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
open OMA.R_Rule30_centerColumn_not_eventually_periodic_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (L : ℕ), L % 2 = 0 → L % 2 ≠ 0 → ∃ a : ℕ, ∀ j < L,
    centerColumn (a+j) = true → centerColumn (a+j+1) = false →
    ∀ k < 11, centerColumn (a+j+1+k) = false

/-- Second half. -/
def H2 : Prop :=
  ∀ (L : ℕ), L % 2 ≠ 0 → L % 2 ≠ 0 → ∃ a : ℕ, ∀ j < L,
    centerColumn (a+j) = true → centerColumn (a+j+1) = false →
    ∀ k < 11, centerColumn (a+j+1+k) = false

theorem main : H1 → H2 →
    OMA.R_Rule30_centerColumn_not_eventually_periodic_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro L
  by_cases hc : L % 2 = 0
  · exact @h1 L hc
  · exact @h2 L hc

end OMA.R_Rule30_centerColumn_not_eventually_periodic_R1_H2_R1_H2_R1
