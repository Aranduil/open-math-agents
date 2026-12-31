import OMAReductions.R_oeis_a217620_R1

-- Reduction oeis-a217620.R1.H1.R1 of step oeis-a217620.R1.H1
-- Credit: @Gonhog-Creator

/-!
Band split at n = 10^4 of the Mersenne-compositeness claim for primes
q n = 2n^2 + 82n + 39 with n even. H1 covers the finite band: all 359
admissible n with 38 < n <= 10000 were tested externally - for 355 a
prime divisor r = 2*k*q(n) + 1 of 2^(q n) - 1 was found (largest k
needed 1658957), and the remaining four exponents 58711, 124699,
130783, 163363 lie below the GIMPS-exhaustive Mersenne frontier
57885161 and are not known Mersenne exponents, so those Mersenne
numbers are composite as well. H2 is the open tail.
-/

namespace OMA.R_oeis_a217620_R1_H1_R1

open OMA.S_oeis_a217620

/-- Finite band, externally verified. -/
def H1 : Prop := ∀ n : ℕ, 38 < n → n ≤ 10000 → n % 2 = 0 → (q n).Prime →
    ¬ (2 ^ q n - 1).Prime

/-- Open tail. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → n % 2 = 0 → (q n).Prime →
    ¬ (2 ^ q n - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a217620_R1.H1 := by
  intro h1 h2 n hn heven hq
  by_cases hle : n ≤ 10000
  · exact h1 n hn hle heven hq
  · exact h2 n (Nat.lt_of_not_ge hle) heven hq

end OMA.R_oeis_a217620_R1_H1_R1
