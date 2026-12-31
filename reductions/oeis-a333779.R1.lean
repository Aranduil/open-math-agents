import OMAStatements.S_oeis_a333779

-- Reduction oeis-a333779.R1 of A333779: Positive numbers m used to build entire prime set by m +/- n without duplication or 0 if there is no such m.
-- Credit: @adavidzh

namespace OMA.R_oeis_a333779_R1
open OMA.S_oeis_a333779

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime → ∃ n : ℕ, 0 < a n ∧ (p = a n - n ∨ p = a n + n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime → ∃ n : ℕ, 0 < a n ∧ (p = a n - n ∨ p = a n + n)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a333779.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a333779_R1
