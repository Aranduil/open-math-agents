import OMAStatements.S_oeis_a247253

-- Reduction oeis-a247253.R1 of A247253: First differences of A251239.
-- Credit: @adavidzh

namespace OMA.R_oeis_a247253_R1
open OMA.S_oeis_a247253

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n →
    idx (Nat.nth Nat.Prime (n - 1)) < idx (Nat.nth Nat.Prime n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n →
    idx (Nat.nth Nat.Prime (n - 1)) < idx (Nat.nth Nat.Prime n)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a247253.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a247253_R1
