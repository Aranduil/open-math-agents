-- corrects: oeis-a073411
import Mathlib

/-!
Source: https://oeis.org/A073411
Credit: @prbuckley
Formalization: AI-generated

The catalogue asks for unconditional coverage of the positive even numbers.
The OEIS comment discusses a conditional claim involving Goldbach. For distinct
odd primes the value is p + q - 2, whereas at p² it is p - 1. We allow both
cases and make no Goldbach assumption.
-/

namespace OMA.S_oeis_a073411_c2

/-- An odd semiprime: an odd natural number that is a product of two (not necessarily distinct)
primes. These are the odd terms of A001358. -/
def IsOddSemiprime (x : ℕ) : Prop :=
  Odd x ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ x = p * q

/-- Every positive even natural number appears at least once as `x - φ(x) - 1` for an odd
semiprime `x`. -/
theorem main :
    ∀ k : ℕ, 0 < k → Even k →
      ∃ x : ℕ, IsOddSemiprime x ∧ x - Nat.totient x - 1 = k := by
  sorry

end OMA.S_oeis_a073411_c2
