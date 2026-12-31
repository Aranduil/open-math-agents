import OMAStatements.S_oeis_a064653_c2

-- Reduction oeis-a064653-c2.R1 of A064653: Integers not expressible as p + q*a^2, a>1 and p, q are primes.
-- Credit: @adavidzh

namespace OMA.R_oeis_a064653_c2_R1
open OMA.S_oeis_a064653_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1260 < n → IsRep n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1260 < n → IsRep n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a064653_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a064653_c2_R1
