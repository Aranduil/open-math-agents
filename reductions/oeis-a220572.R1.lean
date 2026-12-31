import OMAStatements.S_oeis_a220572

-- Reduction oeis-a220572.R1 of A220572: Number of ways to write 2n-1=x+y (x,y>=0) with x^18+3*y^18 prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a220572_R1
open OMA.S_oeis_a220572

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ x y : ℕ, x + y = 2 * n - 1 ∧ (x ^ 18 + 3 * y ^ 18).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ x y : ℕ, x + y = 2 * n - 1 ∧ (x ^ 18 + 3 * y ^ 18).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a220572.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a220572_R1
