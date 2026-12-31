import OMAStatements.S_oeis_a327966

-- Reduction oeis-a327966.R1 of A327966: Number of iterations of "tamed variant of arithmetic derivative", A327965 needed to reach 0 from n, or -1 if zero is never reached
-- Credit: @adavidzh

namespace OMA.R_oeis_a327966_R1
open OMA.S_oeis_a327966
open scoped BigOperators

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → ∃ t : ℕ, Nat.iterate step t n = 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → ∃ t : ℕ, Nat.iterate step t n = 0

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a327966.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a327966_R1
