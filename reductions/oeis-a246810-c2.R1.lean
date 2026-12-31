import OMAStatements.S_oeis_a246810_c2

-- Reduction oeis-a246810-c2.R1 of A246810: a(n) is the smallest number m such that np(m) = n, where np(m) is number of primes p such that prime(m) < p < prime(m)^(1 + 1/m).
-- Credit: @adavidzh

namespace OMA.R_oeis_a246810_c2_R1
open OMA.S_oeis_a246810_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ np m = n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ np m = n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a246810_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a246810_c2_R1
