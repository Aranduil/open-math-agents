import OMAStatements.S_oeis_a033451

-- Reduction oeis-a033451.R1 of A033451: Initial prime in set of 4 consecutive primes with common difference 6.
-- Credit: @adavidzh

namespace OMA.R_oeis_a033451_R1
open OMA.S_oeis_a033451

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → ∃ n d : ℕ, ∀ i < k, Nat.nth Nat.Prime (n + i) = Nat.nth Nat.Prime n + i * d

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → ∃ n d : ℕ, ∀ i < k, Nat.nth Nat.Prime (n + i) = Nat.nth Nat.Prime n + i * d

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a033451.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a033451_R1
