import OMAStatements.S_oeis_a239579

-- Reduction oeis-a239579.R1 of A239579: a(n) = |{0 < k <= n: prime(prime(prime(k*n))) - 2 is prime}|.
-- Credit: @adavidzh

namespace OMA.R_oeis_a239579_R1
open OMA.S_oeis_a239579

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 9 < n →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (nthPrime (nthPrime (nthPrime (k * n))) - 2)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 9 < n →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (nthPrime (nthPrime (nthPrime (k * n))) - 2)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a239579.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a239579_R1
