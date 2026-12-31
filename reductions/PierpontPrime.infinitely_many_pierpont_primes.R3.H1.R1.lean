import OMAReductions.R_PierpontPrime_infinitely_many_pierpont_primes_R3

-- Reduction PierpontPrime.infinitely_many_pierpont_primes.R3.H1.R1 of step PierpontPrime.infinitely_many_pierpont_primes.R3.H1
-- Credit: @adavidzh


namespace OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R3_H1_R1


/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (IsPrimePow n ∧ ∃ a b : ℕ, n = 2 ^ a * 3 ^ b + 1) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (IsPrimePow n ∧ ∃ a b : ℕ, n = 2 ^ a * 3 ^ b + 1) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R3.H1 := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R3_H1_R1
