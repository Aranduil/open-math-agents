import OMAStatements.S_oeis_a245089

-- Reduction oeis-a245089.R1 of A245089: The unique integer r with |r| < prime(n)/2 such that B{prime(n)-2}(1/3) == r (mod prime(n)), where Bm(x) denotes the Bernoulli pol
-- Credit: @adavidzh

namespace OMA.R_oeis_a245089_R1
open OMA.S_oeis_a245089

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p.Prime ∧ 3 < p ∧ (p : ℤ) ∣ (bern p).num) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p.Prime ∧ 3 < p ∧ (p : ℤ) ∣ (bern p).num) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a245089.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a245089_R1
