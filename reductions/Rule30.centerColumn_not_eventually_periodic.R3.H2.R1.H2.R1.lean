import OMAReductions.R_Rule30_centerColumn_not_eventually_periodic_R3_H2_R1

-- Reduction Rule30.centerColumn_not_eventually_periodic.R3.H2.R1.H2.R1 of step Rule30.centerColumn_not_eventually_periodic.R3.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Rule30_centerColumn_not_eventually_periodic_R3_H2_R1_H2_R1

open Finset Rule30
open OMA.R_Rule30_centerColumn_not_eventually_periodic_R3

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → k % 2 ≠ 0 → 0 < k → ∃ b e : ℕ,
    ((range (k * k)).filter fun i => centerColumn (b + 2 ^ e * i) ≠ false).card < k

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → k % 2 ≠ 0 → 0 < k → ∃ b e : ℕ,
    ((range (k * k)).filter fun i => centerColumn (b + 2 ^ e * i) ≠ false).card < k

theorem main : H1 → H2 →
    OMA.R_Rule30_centerColumn_not_eventually_periodic_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_Rule30_centerColumn_not_eventually_periodic_R3_H2_R1_H2_R1
