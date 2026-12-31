import OMAStatements.S_oeis_a363593_c2

-- Reduction oeis-a363593-c2.R1 of A363593: Numbers k such that both A359804(k) and A359804(k+1) are odd.
-- Credit: @adavidzh

namespace OMA.R_oeis_a363593_c2_R1
open OMA.S_oeis_a363593_c2

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | (1 ≤ k ∧ Odd (b k) ∧ Odd (b (k + 1))) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | (1 ≤ k ∧ Odd (b k) ∧ Odd (b (k + 1))) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a363593_c2.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a363593_c2_R1
