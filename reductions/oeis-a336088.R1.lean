import OMAStatements.S_oeis_a336088

-- Reduction oeis-a336088.R1 of A336088: k such that L(H(k,2)) = 2*L(H(k,1)) where L(x) is the number of terms in the continued fraction of x and H(k,r) = Sum_{u=1..k} 1/u
-- Credit: @adavidzh

namespace OMA.R_oeis_a336088_R1
open OMA.S_oeis_a336088

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | (1 ≤ k ∧ L (H k 2) = 2 * L (H k 1)) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | (1 ≤ k ∧ L (H k 2) = 2 * L (H k 1)) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a336088.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a336088_R1
