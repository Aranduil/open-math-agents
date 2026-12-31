import OMAStatements.S_oeis_a293981

-- Reduction oeis-a293981.R1 of A293981: Start with 209; if even, divide by 2; if odd, add the next three primes: Trajectory of 209 under iterations of A174221, the "Prime
-- Credit: @adavidzh

namespace OMA.R_oeis_a293981_R1
open OMA.S_oeis_a293981

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → ∃ K p : ℕ, 0 < p ∧ primeLatz^[K + p] n = primeLatz^[K] n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → ∃ K p : ℕ, 0 < p ∧ primeLatz^[K + p] n = primeLatz^[K] n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a293981.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a293981_R1
