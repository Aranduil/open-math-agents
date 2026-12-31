import OMAStatements.S_oeis_a178169

-- Reduction oeis-a178169.R1 of A178169: Numbers in A178168, sorted.
-- Credit: @adavidzh

namespace OMA.R_oeis_a178169_R1
open OMA.S_oeis_a178169

/-- First half. -/
def H1 : Prop :=
  ∀ (m n : ℕ), m % 2 = 0 → 1 ≤ m → 1 ≤ n → (∃ k, collatz^[k] m = 1) → (∃ k, collatz^[k] n = 1) →
      trajProd m = trajProd n → m = n

/-- Second half. -/
def H2 : Prop :=
  ∀ (m n : ℕ), m % 2 ≠ 0 → 1 ≤ m → 1 ≤ n → (∃ k, collatz^[k] m = 1) → (∃ k, collatz^[k] n = 1) →
      trajProd m = trajProd n → m = n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a178169.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m n
  by_cases hc : m % 2 = 0
  · exact @h1 m n hc
  · exact @h2 m n hc

end OMA.R_oeis_a178169_R1
