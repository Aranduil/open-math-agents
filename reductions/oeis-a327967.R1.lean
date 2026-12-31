import OMAStatements.S_oeis_a327967

-- Reduction oeis-a327967.R1 of A327967: Positions of records in A327966.
-- Credit: @adavidzh

namespace OMA.R_oeis_a327967_R1
open OMA.S_oeis_a327967
open scoped BigOperators

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → IsLeast {k : ℕ | stoppingTime k = (n : ℤ)} (Nat.nth IsRecord n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → IsLeast {k : ℕ | stoppingTime k = (n : ℤ)} (Nat.nth IsRecord n)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a327967.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a327967_R1
