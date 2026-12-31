import OMAStatements.S_oeis_a237659

-- Reduction oeis-a237659.R1 of A237659: Primes p with pi(p) and pi(p^2) both prime, where pi(.) is given by A000720.
-- Credit: @adavidzh

namespace OMA.R_oeis_a237659_R1
open OMA.S_oeis_a237659

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p.Prime ∧ (Nat.primeCounting p).Prime ∧ (Nat.primeCounting (p ^ 2)).Prime) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p.Prime ∧ (Nat.primeCounting p).Prime ∧ (Nat.primeCounting (p ^ 2)).Prime) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a237659.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a237659_R1
