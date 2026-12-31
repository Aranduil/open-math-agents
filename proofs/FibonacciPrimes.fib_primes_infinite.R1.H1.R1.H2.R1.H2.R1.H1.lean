import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1_H2_R1_H2_R1

-- Credit: @charlesbreeze
-- Credit: @adavidzh (parent)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406371

theorem OMA.solution : OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro N h1 h2
  exact absurd h1 h2
