import OMAStatements.S_oeis_a210505

-- Reduction oeis-a210505.R1 of A210505: Numbers k for which 2*k+7, 4*k+7, 6*k+7, 8*k+7, 10*k+7 and 12*k+7 are primes.
-- Credit: @adavidzh

namespace OMA.R_oeis_a210505_R1
open OMA.S_oeis_a210505

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime → p % 2 = 1 →
    Set.Infinite {k : ℕ | ∀ i : ℕ, 0 < i → i < p → (2 * i * k + p).Prime}

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime → p % 2 = 1 →
    Set.Infinite {k : ℕ | ∀ i : ℕ, 0 < i → i < p → (2 * i * k + p).Prime}

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a210505.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a210505_R1
