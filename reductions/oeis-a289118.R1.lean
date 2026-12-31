import OMAStatements.S_oeis_a289118

-- Reduction oeis-a289118.R1 of A289118: Least prime beginning a string, of length at least n, of consecutive primes which alternate between types 4*k+1 and 4*k+3 or 4*k+3
-- Credit: @adavidzh

namespace OMA.R_oeis_a289118_R1
open OMA.S_oeis_a289118

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → ∃ i : ℕ, Alternates i n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → ∃ i : ℕ, Alternates i n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a289118.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a289118_R1
