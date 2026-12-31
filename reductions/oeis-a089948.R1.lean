import OMAStatements.S_oeis_a089948

-- Reduction oeis-a089948.R1 of A089948: Smallest prime factor of the concatenation of the first n odd primes.
-- Credit: @adavidzh

namespace OMA.R_oeis_a089948_R1
open OMA.S_oeis_a089948

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n → ¬ Nat.Prime (oddPrimeConcat n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n → ¬ Nat.Prime (oddPrimeConcat n)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a089948.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a089948_R1
