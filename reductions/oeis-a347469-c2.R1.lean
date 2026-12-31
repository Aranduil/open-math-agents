import OMAStatements.S_oeis_a347469_c2

-- Reduction oeis-a347469-c2.R1 of A347469: For irrational r > 1, let B(r) denote the Beatty sequence for r. Let (s(n)) be the increasing sequence of numbers in both B(sqrt(2
-- Credit: @adavidzh

namespace OMA.R_oeis_a347469_c2_R1
open OMA.S_oeis_a347469_c2

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | (1 ≤ k ∧ s k = ⌊(k : ℝ) * Real.sqrt 6⌋₊) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | (1 ≤ k ∧ s k = ⌊(k : ℝ) * Real.sqrt 6⌋₊) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a347469_c2.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a347469_c2_R1
