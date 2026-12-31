import OMAStatements.S_oeis_a060035_c2

-- Reduction oeis-a060035-c2.R1 of A060035: Least m >= 0 such that 2^m has n 2's in its base-3 expansion.
-- Credit: @adavidzh

namespace OMA.R_oeis_a060035_c2_R1
open OMA.S_oeis_a060035_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → (Nat.digits 3 (2 ^ m)).count 2 ≠ 42

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → (Nat.digits 3 (2 ^ m)).count 2 ≠ 42

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a060035_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a060035_c2_R1
