import OMAReductions.R_FactorialPrime_infinitely_many_factorial_primes_R1_H2_R1_H2_R1

-- Credit: @charlesbreeze
-- Credit: @adavidzh (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23a2470dad8e53d5b9ba7691fe854bcfe43ba0ee/reductions/FactorialPrime.infinitely_many_factorial_primes.R1.H2.R1.H2.R1.lean

theorem OMA.solution : OMA.R_FactorialPrime_infinitely_many_factorial_primes_R1_H2_R1_H2_R1.H1 := by
  intro m he ho
  exact (ho he).elim
