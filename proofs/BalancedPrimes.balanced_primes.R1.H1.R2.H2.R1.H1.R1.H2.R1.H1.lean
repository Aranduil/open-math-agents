import OMAReductions.R_BalancedPrimes_balanced_primes_R1_H1_R2_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_BalancedPrimes_balanced_primes_R1_H1_R2_H2_R1_H1_R1_H2_R1.H1 :=
  fun _ _ h0 h1 => False.elim (h1 h0)
