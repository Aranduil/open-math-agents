import OMAStatements.S_mo_441001

-- Reduction mo-441001.R1 of Conjecture about primes and Fibonacci numbers
-- Credit: @adavidzh

namespace OMA.R_mo_441001_R1
open OMA.S_mo_441001

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 4 < m → ¬ 2 ∣ m → ¬ 3 ∣ m → ∃ n : ℕ, 0 < n ∧ (Nat.fib (m + n) - Nat.fib n).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 4 < m → ¬ 2 ∣ m → ¬ 3 ∣ m → ∃ n : ℕ, 0 < n ∧ (Nat.fib (m + n) - Nat.fib n).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_441001.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_mo_441001_R1
