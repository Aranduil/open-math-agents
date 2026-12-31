import OMAStatements.S_mo_134533

-- Reduction mo-134533.R1 of Is there a proof that OEIS-A002387 is $[ e^{n-\gamma} ]$?
-- Credit: @adavidzh

namespace OMA.R_mo_134533_R1
open OMA.S_mo_134533

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → (a n : ℤ) = round (Real.exp ((n : ℝ) - Real.eulerMascheroniConstant))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → (a n : ℤ) = round (Real.exp ((n : ℝ) - Real.eulerMascheroniConstant))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_134533.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_mo_134533_R1
