import OMAReductions.R_WilsonPrime_infinitely_many_wilson_primes_R1_H2_R1_H2_R1

-- Reduction WilsonPrime.infinitely_many_wilson_primes.R1.H2.R1.H2.R1.H2.R1 of step WilsonPrime.infinitely_many_wilson_primes.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_WilsonPrime_infinitely_many_wilson_primes_R1_H2_R1_H2_R1_H2_R1

open Filter Asymptotics WilsonPrime

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → m % 2 ≠ 0 → 300 < m → ∃ N : ℕ, m ≤ (({p : ℕ | IsWilsonPrime p}) ∩ Set.Iio N).ncard

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → m % 2 ≠ 0 → 300 < m → ∃ N : ℕ, m ≤ (({p : ℕ | IsWilsonPrime p}) ∩ Set.Iio N).ncard

theorem main : H1 → H2 →
    OMA.R_WilsonPrime_infinitely_many_wilson_primes_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_WilsonPrime_infinitely_many_wilson_primes_R1_H2_R1_H2_R1_H2_R1
