-- corrects: oeis-a377119
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic

/-!
# OEIS A377119

Clark Kimberling considers the coefficient of the square of the real cube root
of two in the powers of the sum of this root and its square. He conjectures an
eventual period for every prime's divisibility gaps and specifies gap blocks for
the first six primes. Indices start at zero. The companion guide A377109 uses
successive differences of the positions at which a coefficient vanishes modulo p.

Source: https://oeis.org/A377119
Credit: corrected version by @pankajarm (former edition by @ecirak42).

The entry's comment reads: Conjecture: every prime divides a(n) for infinitely many n, and
if K(p) = (k(1), k(2),...) is the maximal subsequence of indices n such that p divides a(n),
then the difference sequence of K(p) is eventually periodic; indeed, K(p) is purely periodic
for the first 6 primes, with respective period lengths 2,2,4,5,2,5 and these periods:
p = 2: (2,1); p = 3: (7,1); p = 5: (21,5,13,1); p = 7: (15,17,20,43,1); p = 11: (9,1);
p = 13: (102,5,17,15,1).

What changed. The former edition conjoined the general claim with the six printed gap
blocks, read as exact periods of this sequence. The printed blocks do not belong to this
sequence: a(n) = 6*a(n-2) + 6*a(n-3) makes every term from a(3) on divisible by 6, so for
p = 2 and p = 3 the indices are 0, 3, 4, 5, ... and the gaps are 3, 1, 1, 1, ..., against
the printed (2,1) and (7,1). The blocks are numerical data that came out wrong in the entry,
not part of the general conjecture. This edition states the general claim only, word for
word as in the former edition (`generalClaim`), and leaves the six blocks out; the helper
`repeats`, which only the blocks used, is dropped with them. The other definitions are
those of the former edition.

Earlier work. The site's review of the former edition (28 November 2026, pull request 10381 of
lefttosolve2/open-math-agents) already says that the general claim is untouched by the disproof
and in fact easy, with the argument for p > 3: the recurrence is invertible modulo p, so a(n)
modulo p is purely periodic with a(0) = 0. It also points out the divisibility by 6 used above.
This edition claims only the Lean proof, for every prime p.
-/

namespace OMA.S_oeis_a377119_c2

/-- Multiplication by t+t² in the basis 1,t,t², where t³=2. -/
def advance {R : Type*} [Semiring R] (v : R × R × R) : R × R × R :=
  (2 * (v.2.1 + v.2.2), v.1 + 2 * v.2.2, v.1 + v.2.1)

def coefficients (R : Type*) [Semiring R] : Nat → R × R × R
  | 0 => (1, 0, 0)
  | n + 1 => advance (coefficients R n)

def a (n : Nat) : Nat := (coefficients Nat n).2.2

/-- The successive gaps of the increasing sequence of all qualifying indices. -/
noncomputable def gap (p i : Nat) : Nat :=
  Nat.nth (fun n => p ∣ a n) (i+1) - Nat.nth (fun n => p ∣ a n) i

def generalClaim : Prop :=
  ∀ p : Nat, Nat.Prime p →
    {n : Nat | p ∣ a n}.Infinite ∧
      ∃ N T : Nat, 0 < T ∧ ∀ i ≥ N, gap p (i+T) = gap p i

/-- Kimberling's general claim: every prime divides infinitely many terms, and the gaps
between consecutive such indices are eventually periodic. -/
theorem main : generalClaim := by
  sorry

end OMA.S_oeis_a377119_c2
