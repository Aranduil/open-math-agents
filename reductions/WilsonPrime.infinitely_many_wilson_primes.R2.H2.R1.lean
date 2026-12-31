import OMAReductions.R_WilsonPrime_infinitely_many_wilson_primes_R2

-- Reduction WilsonPrime.infinitely_many_wilson_primes.R2.H2.R1 of step WilsonPrime.infinitely_many_wilson_primes.R2.H2
-- Credit: @adavidzh


namespace OMA.R_WilsonPrime_infinitely_many_wilson_primes_R2_H2_R1

open WilsonPrime

/-- First half. -/
def H1 : Prop :=
  ∀ (N : ℕ), N % 2 = 0 → ∃ p : ℕ, N < p ∧ p.Prime ∧ 5 ≤ p ∧
    p ∣ ∑ a ∈ Finset.Icc 1 (p - 1), (a ^ (p - 1) - 1) / p

/-- Second half. -/
def H2 : Prop :=
  ∀ (N : ℕ), N % 2 ≠ 0 → ∃ p : ℕ, N < p ∧ p.Prime ∧ 5 ≤ p ∧
    p ∣ ∑ a ∈ Finset.Icc 1 (p - 1), (a ^ (p - 1) - 1) / p

theorem main : H1 → H2 →
    OMA.R_WilsonPrime_infinitely_many_wilson_primes_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N
  by_cases hc : N % 2 = 0
  · exact @h1 N hc
  · exact @h2 N hc

end OMA.R_WilsonPrime_infinitely_many_wilson_primes_R2_H2_R1
