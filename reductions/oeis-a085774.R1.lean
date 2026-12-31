import OMAStatements.S_oeis_a085774

-- Reduction oeis-a085774.R1 of A085774: Numbers k such that (k / sum of digits of k) and (k+1 / sum of digits of k+1) are both semiprime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a085774_R1
open OMA.S_oeis_a085774

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | (hasSemiprimeQuotient k ∧ hasSemiprimeQuotient (k + 1)) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | (hasSemiprimeQuotient k ∧ hasSemiprimeQuotient (k + 1)) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a085774.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a085774_R1
