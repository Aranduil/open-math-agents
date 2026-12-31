import OMAStatements.S_wp_are_there_infinitely_many_kummer_primes

-- Reduction wp-are-there-infinitely-many-kummer-primes.R1 of Are there infinitely many Kummer primes?
-- Credit: @adavidzh

namespace OMA.R_wp_are_there_infinitely_many_kummer_primes_R1
open OMA.S_wp_are_there_infinitely_many_kummer_primes

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | ((kummerNumber n).Prime) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | ((kummerNumber n).Prime) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_are_there_infinitely_many_kummer_primes.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_wp_are_there_infinitely_many_kummer_primes_R1
