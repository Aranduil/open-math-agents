import OMAStatements.S_oeis_a100481

-- Reduction oeis-a100481.R1 of A100481: Greatest prime factor in A095117(n).
-- Credit: @adavidzh

namespace OMA.R_oeis_a100481_R1
open OMA.S_oeis_a100481

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime → {n : ℕ | 1 ≤ n ∧ a n = p}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime → {n : ℕ | 1 ≤ n ∧ a n = p}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a100481.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a100481_R1
