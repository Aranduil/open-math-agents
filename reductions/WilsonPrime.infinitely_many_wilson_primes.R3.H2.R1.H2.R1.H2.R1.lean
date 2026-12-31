import OMAReductions.R_WilsonPrime_infinitely_many_wilson_primes_R3_H2_R1_H2_R1

-- Reduction WilsonPrime.infinitely_many_wilson_primes.R3.H2.R1.H2.R1.H2.R1 of step WilsonPrime.infinitely_many_wilson_primes.R3.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_WilsonPrime_infinitely_many_wilson_primes_R3_H2_R1_H2_R1_H2_R1

open Finset
open OMA.R_WilsonPrime_infinitely_many_wilson_primes_R3

/-- First half. -/
def H1 : Prop :=
  ∀ (L : ℕ), L % 2 = 0 → L % 2 ≠ 0 → L % 2 ≠ 0 → ∃ n : ℕ, L < n ∧
    (4^n*(n.factorial:ZMod ((2*n+1)^2)))^2 = (-1)^(n+1)

/-- Second half. -/
def H2 : Prop :=
  ∀ (L : ℕ), L % 2 ≠ 0 → L % 2 ≠ 0 → L % 2 ≠ 0 → ∃ n : ℕ, L < n ∧
    (4^n*(n.factorial:ZMod ((2*n+1)^2)))^2 = (-1)^(n+1)

theorem main : H1 → H2 →
    OMA.R_WilsonPrime_infinitely_many_wilson_primes_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro L
  by_cases hc : L % 2 = 0
  · exact @h1 L hc
  · exact @h2 L hc

end OMA.R_WilsonPrime_infinitely_many_wilson_primes_R3_H2_R1_H2_R1_H2_R1
