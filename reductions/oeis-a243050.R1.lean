import OMAStatements.S_oeis_a243050

-- Reduction oeis-a243050.R1 of A243050: Composite integers n such that n-1 divided by the binary period of 1/n (=A007733(n)) equals an integral power of 2.
-- Credit: @adavidzh

namespace OMA.R_oeis_a243050_R1
open OMA.S_oeis_a243050

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 5 ≤ k → ¬ (Nat.fermatNumber k).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 5 ≤ k → ¬ (Nat.fermatNumber k).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a243050.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a243050_R1
