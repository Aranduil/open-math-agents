import OMAStatements.S_oeis_a352582

-- Reduction oeis-a352582.R1 of A352582: Two-column array read by rows, where the n-th row is the least pair of integers (p, q) such that f(p) = f(n) + q*f(n+1) where f(n)
-- Credit: @adavidzh

namespace OMA.R_oeis_a352582_R1
open OMA.S_oeis_a352582

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ q : ℕ, 1 ≤ q ∧ IsP (f n + q * f (n + 1))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ q : ℕ, 1 ≤ q ∧ IsP (f n + q * f (n + 1))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a352582.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a352582_R1
