import OMAStatements.S_oeis_a385658

-- Reduction oeis-a385658.R1 of A385658: Least prime p < 2n*(n+1) such that the polynomial Sum_{k=1..n} tau(k)*x^(n-k) is irreducible modulo p, or 1 if such p does not exi
-- Credit: @adavidzh

namespace OMA.R_oeis_a385658_R1
open OMA.S_oeis_a385658
open Polynomial

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 < n →
    ∃ p : ℕ, Nat.Prime p ∧ p < 2 * n * (n + 1) ∧
      Irreducible ((P n).map (algebraMap ℤ (ZMod p)))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 < n →
    ∃ p : ℕ, Nat.Prime p ∧ p < 2 * n * (n + 1) ∧
      Irreducible ((P n).map (algebraMap ℤ (ZMod p)))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a385658.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a385658_R1
