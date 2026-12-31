import OMAReductions.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1

-- Reduction ProthPrime.infinitely_many_proth_primes_multiplier_three.R1.H2.R1 of step ProthPrime.infinitely_many_proth_primes_multiplier_three.R1.H2
-- Credit: @adavidzh


namespace OMA.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  { j : ℕ | ((5 : ZMod (12 * 16 ^ j + 1)) ^ (6 * 16 ^ j) = -1) ∧ j % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { j : ℕ | ((5 : ZMod (12 * 16 ^ j + 1)) ^ (6 * 16 ^ j) = -1) ∧ j % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    OMA.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1.H2 := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1_H2_R1
