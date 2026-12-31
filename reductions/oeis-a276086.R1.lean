import OMAStatements.S_oeis_a276086

-- Reduction oeis-a276086.R1 of A276086: Primorial base exp-function: digits in primorial base representation of n become the exponents of successive prime factors whose p
-- Credit: @adavidzh

namespace OMA.R_oeis_a276086_R1
open OMA.S_oeis_a276086

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → n ≠ 6 → ∀ k : ℕ, 1 ≤ k → (arithDeriv^[k]) n ≠ primorialExp n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → n ≠ 6 → ∀ k : ℕ, 1 ≤ k → (arithDeriv^[k]) n ≠ primorialExp n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a276086.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a276086_R1
