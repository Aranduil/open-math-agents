import OMAStatements.S_oeis_a236397

-- Reduction oeis-a236397.R1 of A236397: Weight of the largest-weight sunflower-free set of width n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a236397_R1
open OMA.S_oeis_a236397

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → Even n → maxSunflowerWeight (n + 1) = 2 * maxCapSetSize n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → Even n → maxSunflowerWeight (n + 1) = 2 * maxCapSetSize n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a236397.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a236397_R1
