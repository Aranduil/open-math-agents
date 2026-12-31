import OMAReductions.R_WilsonPrime_infinitely_many_wilson_primes_R1_H2_R1_H1_R1_H2_R1

-- Step WilsonPrime.infinitely_many_wilson_primes.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @doncan-orozco

-- The hypotheses m % 2 = 0 and m % 2 != 0 cannot both hold, so H1 is vacuously true:
-- the reduction splits on m % 2 = 0 while m % 2 != 0 is already assumed, leaving this case empty.
theorem OMA.solution : OMA.R_WilsonPrime_infinitely_many_wilson_primes_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m heven hodd _
  exfalso
  omega
