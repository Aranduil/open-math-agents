-- corrects: oeis-a058048
import Mathlib

/-!
OEIS A058048. Reaching 1 for the omitted primes through 401.
Source: https://oeis.org/A058048
Credit: @JensFred

The finite set below is the complement of the displayed OEIS terms among
primes P with 3 < P ≤ 401. Absence from the data is conjectural evidence only.
-/

namespace OMA.S_oeis_a058048_c2

def generalizedCollatzStep (p x : ℕ) : ℕ :=
  if p < Nat.minFac x then x * p + 1 else x / Nat.minFac x

def missingPrimes : Finset ℕ :=
  {5, 7, 29, 41, 79, 89, 107, 109, 127, 149, 157, 179, 191, 199, 211,
    307, 311, 317, 337, 349, 359, 397}

theorem main :
    ∀ p ∈ missingPrimes, ∀ n : ℕ, 1 < n →
      ∃ k : ℕ, (generalizedCollatzStep p)^[k] n = 1 := by
  sorry

end OMA.S_oeis_a058048_c2
