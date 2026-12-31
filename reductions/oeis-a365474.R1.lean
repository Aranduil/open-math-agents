import OMAStatements.S_oeis_a365474

-- Reduction oeis-a365474.R1 of A365474: a(n) = A365339(10^n).
-- Credit: @adavidzh

namespace OMA.R_oeis_a365474_R1
open OMA.S_oeis_a365474

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 5 ≤ n → a n = Nat.primeCounting (10 ^ n) + 64

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 5 ≤ n → a n = Nat.primeCounting (10 ^ n) + 64

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a365474.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a365474_R1
