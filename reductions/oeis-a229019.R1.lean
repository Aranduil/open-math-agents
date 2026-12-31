import OMAStatements.S_oeis_a229019

-- Reduction oeis-a229019.R1 of A229019: Minimal position at which the sequence defined in the same way as A159559 but with initial term prime(n) merges with A159559; a(n)
-- Credit: @adavidzh

namespace OMA.R_oeis_a229019_R1
open OMA.S_oeis_a229019

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n → 0 < a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n → 0 < a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a229019.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a229019_R1
