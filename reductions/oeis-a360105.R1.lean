import OMAStatements.S_oeis_a360105

-- Reduction oeis-a360105.R1 of A360105: Numbers k such that sigma_2(k^2 + 1) == 0 (mod k).
-- Credit: @adavidzh

namespace OMA.R_oeis_a360105_R1
open OMA.S_oeis_a360105

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | (k ∈ S ∧ ∃ n : ℕ, k = Nat.fib n) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | (k ∈ S ∧ ∃ n : ℕ, k = Nat.fib n) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a360105.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a360105_R1
