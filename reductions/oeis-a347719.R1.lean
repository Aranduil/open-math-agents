import OMAStatements.S_oeis_a347719

-- Reduction oeis-a347719.R1 of A347719: a(n) is the smallest prime(n)-rough number k that has more divisors than k-1 and more divisors than k+1.
-- Credit: @adavidzh

namespace OMA.R_oeis_a347719_R1
open OMA.S_oeis_a347719

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ArithmeticFunction.cardFactors (a n) ≤ 4

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ArithmeticFunction.cardFactors (a n) ≤ 4

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a347719.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a347719_R1
