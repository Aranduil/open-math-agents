-- corrects: oeis-a232540
import Mathlib

/-!
# A232540: Numbers n such that (n(n+1)/2) modulo sigma(n) = 1; the supersequence conjecture, settled in full

Source: https://oeis.org/A232540 (read on 2026-12-29)
Credit: corrected version by @pankajarm (former edition by @agchua).

Comment of A232540 (unsigned; the entry is by Jaroslav Krizek, Nov 25 2013):
  Conjecture: supersequence of A112774 (semiprimes of the form 6n+4).
A112774 (Semiprimes of the form 6n+4, offset 1) has the data 4, 10, 22, 34, 46, 58, 82, ...; a
semiprime is a product of two primes, not necessarily distinct. A232540 has offset 1 and the
data 10, 22, 34, 46, 58, 82, ..., so its terms are positive integers; sigma(n) is
ArithmeticFunction.sigma 1 n, the sum of the divisors of n, and n(n+1)/2 is an integer, so the
natural-number division below is exact.

What changed. The former edition stated the conjecture only for the terms of A112774 other
than 4 and left out what happens at 4. As printed the conjecture includes the first term
4 = 2*2 of A112774, and there it fails: 4*5/2 = 10 and 10 mod sigma(4) = 10 mod 7 = 3, so 4 is
not a term of A232540. The statement here says both things: 4 is a term of A112774 and not of
A232540 (so the conjecture as printed is false), and every other term of A112774 is a term of
A232540. The definitions are those of the former edition.
-/

namespace OMA.S_oeis_a232540_c2

/-- n is a term of A232540: n >= 1 and (n(n+1)/2) mod sigma(n) = 1. -/
def IsA232540 (n : ℕ) : Prop :=
  1 ≤ n ∧ (n * (n + 1) / 2) % ArithmeticFunction.sigma 1 n = 1

/-- n is a term of A112774: n is a semiprime (a product of two primes) and n = 6m+4 for some
m >= 0, that is, n mod 6 = 4. -/
def IsA112774 (n : ℕ) : Prop :=
  (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p * q) ∧ n % 6 = 4

/-- The conjecture as printed fails at the first term 4 of A112774, and it holds for every other
term of A112774. -/
theorem main : (IsA112774 4 ∧ ¬ IsA232540 4) ∧
    ∀ n : ℕ, IsA112774 n → n ≠ 4 → IsA232540 n := by
  sorry

end OMA.S_oeis_a232540_c2
