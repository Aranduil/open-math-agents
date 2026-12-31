import OMAStatements.S_mo_153426

-- Reduction mo-153426.R1 of Floors of rationals to powers: Infinite number of primes?
-- Credit: @adavidzh

namespace OMA.R_mo_153426_R1
open OMA.S_mo_153426

/-- First half. -/
def H1 : Prop :=
  ∀ (a b : ℕ), a % 2 = 0 → 1 < b → Nat.Coprime a b → b < a →
      {n : ℕ | (⌊((a : ℚ) / b) ^ n⌋₊).Prime}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (a b : ℕ), a % 2 ≠ 0 → 1 < b → Nat.Coprime a b → b < a →
      {n : ℕ | (⌊((a : ℚ) / b) ^ n⌋₊).Prime}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_153426.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a b
  by_cases hc : a % 2 = 0
  · exact @h1 a b hc
  · exact @h2 a b hc

end OMA.R_mo_153426_R1
