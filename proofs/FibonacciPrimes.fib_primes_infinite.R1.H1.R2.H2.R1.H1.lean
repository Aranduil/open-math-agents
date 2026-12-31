import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R2_H2_R1

/-!
# Proof of `FibonacciPrimes.fib_primes_infinite.R1.H1.R2.H2.R1.H1`

The Lucas divisor size bound `D + r ^ 2 ≤ 5 * r ^ 4` follows immediately from the companion
identity `5 * H ^ 2 + L ^ 2 = 5 * L * H + 1` and modular congruence `5 * (a + b) ^ 2 ≡ r ^ 2 [MOD D]`,
already proved as `OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R2_H2_R1.dispersion`.
-/

theorem OMA.solution : OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R2_H2_R1.H1 :=
  OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R2_H2_R1.dispersion
