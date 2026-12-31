import OMAStatements.S_mo_59485_c2

-- Reduction mo-59485-c2.R1 of Roth's theorem, Lang's conjecture and beyond
-- Credit: @adavidzh

namespace OMA.R_mo_59485_c2_R1
open OMA.S_mo_59485_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (α : ℝ), α < 0 → IsAlgebraic ℤ α → Irrational α → ∀ ε : ℝ, 0 < ε →
    {r : ℚ | 3 ≤ r.den ∧
      |α - r| < 1 / ((r.den : ℝ) ^ 2 * Real.log r.den *
        (Real.log (Real.log r.den)) ^ (1 + ε))}.Finite

/-- Second half. -/
def H2 : Prop :=
  ∀ (α : ℝ), ¬ (α < 0) → IsAlgebraic ℤ α → Irrational α → ∀ ε : ℝ, 0 < ε →
    {r : ℚ | 3 ≤ r.den ∧
      |α - r| < 1 / ((r.den : ℝ) ^ 2 * Real.log r.den *
        (Real.log (Real.log r.den)) ^ (1 + ε))}.Finite

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_59485_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro α
  by_cases hc : α < 0
  · exact @h1 α hc
  · exact @h2 α hc

end OMA.R_mo_59485_c2_R1
