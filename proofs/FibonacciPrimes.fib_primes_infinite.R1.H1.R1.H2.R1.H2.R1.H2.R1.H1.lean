import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step FibonacciPrimes.fib_primes_infinite.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction FibonacciPrimes.fib_primes_infinite.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ (N : ℕ), N % 2 = 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ Odd p ∧ (Nat.fib p).Prime

theorem OMA.solution : OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N h0 h1 _
  exact (h1 h0).elim
