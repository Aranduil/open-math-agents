import OMAStatements.S_oeis_a195329

-- Reduction oeis-a195329.R1 of A195329: Records of A195325.
-- Credit: @adavidzh

namespace OMA.R_oeis_a195329_R1
open OMA.S_oeis_a195329

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 2 ≤ m → (∀ k : ℕ, 1 ≤ k → k < m → a k < a m) →
    (a m).Prime ∧ (a m + 2).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 2 ≤ m → (∀ k : ℕ, 1 ≤ k → k < m → a k < a m) →
    (a m).Prime ∧ (a m + 2).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a195329.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a195329_R1
