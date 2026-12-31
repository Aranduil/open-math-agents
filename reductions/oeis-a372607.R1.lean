import OMAStatements.S_oeis_a372607

-- Reduction oeis-a372607.R1 of A372607: Let a(1) = 2, f(n) = a(1)*a(2)*...*a(n-1) for n >= 1 and a(n) = nextludicnumber(f(n)+1) - f(n) for n >= 2, where nextludicnumber(x
-- Credit: @adavidzh

namespace OMA.R_oeis_a372607_R1
open OMA.S_oeis_a372607

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → IsLudic (a n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → IsLudic (a n)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a372607.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a372607_R1
