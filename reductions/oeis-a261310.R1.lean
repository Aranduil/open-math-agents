import OMAStatements.S_oeis_a261310

-- Reduction oeis-a261310.R1 of A261310: a(n+1) = abs(a(n) - gcd(a(n), 10n+9)), a(1) = 1.
-- Credit: @adavidzh

namespace OMA.R_oeis_a261310_R1
open OMA.S_oeis_a261310

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → a n = 0 → (10 * n + 9).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → a n = 0 → (10 * n + 9).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a261310.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a261310_R1
