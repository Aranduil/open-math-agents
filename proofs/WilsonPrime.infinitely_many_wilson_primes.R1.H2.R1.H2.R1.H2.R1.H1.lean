import OMAReductions.R_WilsonPrime_infinitely_many_wilson_primes_R1_H2_R1_H2_R1_H2_R1

-- Step WilsonPrime.infinitely_many_wilson_primes.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction WilsonPrime.infinitely_many_wilson_primes.R1.H2.R1.H2.R1.H2.R1
-- Credit: @doncan-orozco
-- The two parity hypotheses contradict each other.

theorem OMA.solution : OMA.R_WilsonPrime_infinitely_many_wilson_primes_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun _ h1 h2 => absurd h1 h2
