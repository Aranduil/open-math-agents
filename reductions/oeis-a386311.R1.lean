import OMAStatements.S_oeis_a386311

-- Reduction oeis-a386311.R1 of A386311: a(1) = 2, a(n+1) is the largest prime p such that b(n+1) = b(n)*(p + a(n))/(p - a(n)) is a positive integer, where b(1) = 1.
-- Credit: @adavidzh

namespace OMA.R_oeis_a386311_R1
open OMA.S_oeis_a386311

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → (f m).1 = pr (m + 1) ∧ ((f m).2 : ℚ) = A352743 m

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → (f m).1 = pr (m + 1) ∧ ((f m).2 : ℚ) = A352743 m

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a386311.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a386311_R1
