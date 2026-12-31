-- corrects: oeis-a241947
import Mathlib

/-!
Source: https://oeis.org/A241947
Credit: @prbuckley
Formalization: AI-generated

Finiteness of the exceptional set in https://oeis.org/A241927.
Its sentinel value 2 signals absence of a representation. Distinct factors
come from https://oeis.org/A050376 and must have equal parity when n is
a square. No separate assertion excludes all squares above 4.
-/

namespace OMA.S_oeis_a241947_c2

/-- Fermi-Dirac primes: numbers of the form `p^(2^k)` with `p` prime. -/
def IsFermiDiracPrime (n : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ n = p ^ (2 ^ k)

/-- `n` is a term of A241947. -/
def IsA241947 (n : ℕ) : Prop :=
  ¬ ∃ k p q : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧
      IsFermiDiracPrime p ∧ IsFermiDiracPrime q ∧ p ≠ q ∧
      (IsSquare n → p % 2 = q % 2) ∧
      n - k ^ 2 = p * q

theorem main :
    ∃ N : ℕ, ∀ n : ℕ, N < n → ¬ IsA241947 n := by
  sorry

end OMA.S_oeis_a241947_c2
