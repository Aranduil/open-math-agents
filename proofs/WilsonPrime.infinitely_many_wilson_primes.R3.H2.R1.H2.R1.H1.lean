import OMAReductions.R_WilsonPrime_infinitely_many_wilson_primes_R3_H2_R1_H2_R1

theorem OMA.solution : OMA.R_WilsonPrime_infinitely_many_wilson_primes_R3_H2_R1_H2_R1.H1 := by
  unfold OMA.R_WilsonPrime_infinitely_many_wilson_primes_R3_H2_R1_H2_R1.H1
  intros
  exfalso
  first | omega | linarith
