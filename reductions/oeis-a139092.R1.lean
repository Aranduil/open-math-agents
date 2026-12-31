import OMAStatements.S_oeis_a139092

-- Reduction oeis-a139092.R1 of A139092: a(n) = number of distinct prime divisors of (9+prime(n)!)/9.
-- Credit: @adavidzh

namespace OMA.R_oeis_a139092_R1
open OMA.S_oeis_a139092

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 4 ≤ n → Squarefree (A139089 n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 4 ≤ n → Squarefree (A139089 n)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a139092.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a139092_R1
