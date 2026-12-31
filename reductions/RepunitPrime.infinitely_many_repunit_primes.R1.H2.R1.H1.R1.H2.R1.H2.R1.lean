import OMAReductions.R_RepunitPrime_infinitely_many_repunit_primes_R1_H2_R1_H1_R1_H2_R1

-- Reduction RepunitPrime.infinitely_many_repunit_primes.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step RepunitPrime.infinitely_many_repunit_primes.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_RepunitPrime_infinitely_many_repunit_primes_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Filter Asymptotics RepunitPrime

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → m % 2 ≠ 0 → m % 2 ≠ 0 → m ≤ 300 → ∃ N : ℕ, m ≤ (({n : ℕ | (repunit10 n).Prime}) ∩ Set.Iio N).ncard

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → m % 2 ≠ 0 → m % 2 ≠ 0 → m ≤ 300 → ∃ N : ℕ, m ≤ (({n : ℕ | (repunit10 n).Prime}) ∩ Set.Iio N).ncard

theorem main : H1 → H2 →
    OMA.R_RepunitPrime_infinitely_many_repunit_primes_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_RepunitPrime_infinitely_many_repunit_primes_R1_H2_R1_H1_R1_H2_R1_H2_R1
