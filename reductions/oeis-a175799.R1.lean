import OMAStatements.S_oeis_a175799

-- Reduction oeis-a175799.R1 of A175799: Number of real zeros of the polynomial whose coefficients are the decimal expansion of Pi truncated to n places (A011545).
-- Credit: @adavidzh

namespace OMA.R_oeis_a175799_R1
open OMA.S_oeis_a175799
open Polynomial

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → (P n).Separable

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → (P n).Separable

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a175799.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a175799_R1
