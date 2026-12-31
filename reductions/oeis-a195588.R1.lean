import OMAStatements.S_oeis_a195588

-- Reduction oeis-a195588.R1 of A195588: a(n) = Sum_{k=0..2*n} (-1)^k * moebius(2*n-k+1) * moebius(k+1).
-- Credit: @adavidzh

namespace OMA.R_oeis_a195588_R1
open OMA.S_oeis_a195588
open ArithmeticFunction

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℤ), m < 0 → {n : ℕ | a n = m}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℤ), ¬ (m < 0) → {n : ℕ | a n = m}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a195588.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m < 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a195588_R1
