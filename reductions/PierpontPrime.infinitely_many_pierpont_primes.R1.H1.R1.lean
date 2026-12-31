import OMAReductions.R_PierpontPrime_infinitely_many_pierpont_primes_R1

-- Reduction PierpontPrime.infinitely_many_pierpont_primes.R1.H1.R1 of step PierpontPrime.infinitely_many_pierpont_primes.R1.H1
-- Credit: @adavidzh

open Set

namespace OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R1_H1_R1

open OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R1

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p.Prime ∧ ∃ a : ℕ, p = 6 ^ a + 1) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p.Prime ∧ ∃ a : ℕ, p = 6 ^ a + 1) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R1.H1 := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R1_H1_R1
