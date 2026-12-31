import OMAStatements.S_oeis_a116979

-- Reduction oeis-a116979.R1 of A116979: Number of distinct representations of primorials as the sum of two primes.
-- Credit: @adavidzh

namespace OMA.R_oeis_a116979_R1
open OMA.S_oeis_a116979

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n →
      goldbachFactor (nthPrimorial n) < goldbachFactor (nthPrimorial (n + 1))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n →
      goldbachFactor (nthPrimorial n) < goldbachFactor (nthPrimorial (n + 1))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a116979.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a116979_R1
