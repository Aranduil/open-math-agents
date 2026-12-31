import OMAStatements.S_oeis_a247341

-- Reduction oeis-a247341.R1 of A247341: Let bk=3...3 consist of k>=1 3's. Then a(n) is the smallest k such that the concatenation 2^n bk is prime, or a(n)=0 if there is n
-- Credit: @adavidzh

namespace OMA.R_oeis_a247341_R1
open OMA.S_oeis_a247341

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → ∃ k : ℕ, 1 ≤ k ∧ (2 ^ n * 10 ^ k + (10 ^ k - 1) / 3).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → ∃ k : ℕ, 1 ≤ k ∧ (2 ^ n * 10 ^ k + (10 ^ k - 1) / 3).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a247341.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a247341_R1
