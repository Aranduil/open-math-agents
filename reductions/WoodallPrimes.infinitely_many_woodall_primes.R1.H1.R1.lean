import OMAReductions.R_WoodallPrimes_infinitely_many_woodall_primes_R1

-- Reduction WoodallPrimes.infinitely_many_woodall_primes.R1.H1.R1 of step WoodallPrimes.infinitely_many_woodall_primes.R1.H1
-- Credit: @adavidzh

open Set

namespace OMA.R_WoodallPrimes_infinitely_many_woodall_primes_R1_H1_R1

open OMA.R_WoodallPrimes_infinitely_many_woodall_primes_R1

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | (k.Prime ∧ (k * 2 ^ k - 1).Prime) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | (k.Prime ∧ (k * 2 ^ k - 1).Prime) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    OMA.R_WoodallPrimes_infinitely_many_woodall_primes_R1.H1 := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_WoodallPrimes_infinitely_many_woodall_primes_R1_H1_R1
