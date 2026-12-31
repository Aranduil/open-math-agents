import OMAStatements.S_oeis_a341670

-- Reduction oeis-a341670.R1 of A341670: a(n) is conjecturally the largest prime p such that, for every prime q > p, q^n - 1 has more divisors than does p^n - 1, or -1 if 
-- Credit: @adavidzh

namespace OMA.R_oeis_a341670_R1
open OMA.S_oeis_a341670

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∀ p : ℕ, IsGreatest (S1 n) p ↔ IsGreatest (S2 n) p

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∀ p : ℕ, IsGreatest (S1 n) p ↔ IsGreatest (S2 n) p

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a341670.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a341670_R1
