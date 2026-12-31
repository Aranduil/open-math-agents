import OMAStatements.S_oeis_a237838

-- Reduction oeis-a237838.R1 of A237838: a(n) = |{0 < k <= n: the number of Sophie Germain primes among 1, ..., k*n is a Sophie Germain prime}|.
-- Credit: @adavidzh

namespace OMA.R_oeis_a237838_R1
open OMA.S_oeis_a237838

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 < n → 0 < a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 < n → 0 < a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a237838.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a237838_R1
