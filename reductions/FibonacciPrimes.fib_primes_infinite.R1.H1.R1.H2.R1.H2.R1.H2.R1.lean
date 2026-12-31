import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1_H2_R1_H2_R1

-- Reduction FibonacciPrimes.fib_primes_infinite.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step FibonacciPrimes.fib_primes_infinite.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1_H2_R1_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (N : ℕ), N % 2 = 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ Odd p ∧ (Nat.fib p).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (N : ℕ), N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ Odd p ∧ (Nat.fib p).Prime

theorem main : H1 → H2 →
    OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N
  by_cases hc : N % 2 = 0
  · exact @h1 N hc
  · exact @h2 N hc

end OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1_H2_R1_H2_R1_H2_R1
