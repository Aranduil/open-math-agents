-- corrects: oeis-a073923
import Mathlib

/-!
# A073923: a(n) = A059661(n) - A059661(n-1) for n >= 3 (corrected edition)

Source: https://oeis.org/A073923
Credit: corrected version by @pankajarm (former edition by @ivillar).

A073923: a(1) = 1, a(n) is the smallest power of 2 not included earlier such that
Sum_{k=1..n} a(k) is prime (offset 1; data 1, 2, 4, 16, 8, 4096, 32, 16384, ...). The formula
section has: Conjecture: a(n) = A059661(n) - A059661(n-1) (R. J. Mathar, May 07 2007).
A059661 (offset 1; data 2, 3, 7, 23, 31, 4127, ...) is, in the words of its name, like A059459,
but each term must be greater than the previous ones; A059459 has a(1) = 2, and a(n+1) is
obtained by writing a(n) in binary and trying to complement just one bit, starting with the
least significant bit, until a new prime is reached.

What changed. The former edition stated the identity for every n >= 2, and it fails at n = 2
(A073923(2) = 2, while A059661(2) - A059661(1) = 3 - 2 = 1), because the partial sums of A073923
start 1, 3 while A059661 starts 2, 3. This edition states it for n >= 3. The site's review of
28 November 2026 (on pull request 33110 of lefttosolve2/open-math-agents) already names n >= 3
as the range evidently intended. The former edition
also gave both sequences the value 0 when no admissible power of 2, or no admissible bit,
exists; whether that ever happens is not known, and the entries give no value in that case.
So the identity is stated here for every n >= 3 up to which A059661 is defined, together with
the fact that the two sequences stop being defined at the same index, if they ever do.

Precisely, for every n >= 3 such that A059661(m) is defined (nonzero below) for 3 <= m < n:
* A073923(n) is defined if and only if A059661(n) is;
* if A059661(n) is defined then A073923(n) = A059661(n) - A059661(n-1).
(A059661(1) = 2 and A059661(2) = 3 are defined.)

Formalization notes (the definitions are those of the former edition, unchanged):
* `terms n` is the list of the first n terms of A073923; when no admissible power of 2 exists
  the next term is set to 0.
* `b` is A059661: from b(n) = x, the next term complements the bit k of x for the least k such
  that x XOR 2^k is a prime greater than x (it is then greater than all earlier terms, which are
  smaller than x, hence new); again 0 if there is no such k. A term that exists is a prime, so
  0 marks exactly the undefined case.
* The identity is stated over the integers.
-/

namespace OMA.S_oeis_a073923_c2

/-- The term following the earlier terms `l`: the smallest power of 2 not in `l` such that the sum
of `l` and this power is prime (0 if there is none). -/
noncomputable def next (l : List ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 2 ^ k ∉ l ∧ (l.sum + 2 ^ k).Prime then 2 ^ Nat.find h else 0

/-- The first `n` terms of A073923. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 => terms (n + 1) ++ [next (terms (n + 1))]

/-- A073923(n), for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

/-- One step of A059661: complement the least significant possible bit of `x` so as to reach a
prime greater than `x` (0 if there is none). -/
noncomputable def flipStep (x : ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, x < x ^^^ 2 ^ k ∧ (x ^^^ 2 ^ k).Prime then x ^^^ 2 ^ Nat.find h else 0

/-- A059661(n), for n ≥ 1: b(1) = 2 and b(n+1) = flipStep(b(n)). -/
noncomputable def b : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => flipStep (b (n + 1))

/-- Mathar's conjecture as recorded in A073923, for n >= 3: as long as A059661 is defined, the
two sequences are defined for the same indices and a(n) = A059661(n) - A059661(n-1). -/
theorem main : ∀ n : ℕ, 3 ≤ n → (∀ m : ℕ, 3 ≤ m → m < n → b m ≠ 0) →
    ((a n = 0 ↔ b n = 0) ∧ (b n ≠ 0 → (a n : ℤ) = b n - b (n - 1))) := by
  sorry

end OMA.S_oeis_a073923_c2
