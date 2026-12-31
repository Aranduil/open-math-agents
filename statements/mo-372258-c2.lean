-- corrects: mo-372258
import Mathlib

/-!
Source: https://mathoverflow.net/questions/372258
Credit: corrected version by @pankajarm (former edition by @zarnab222-dev).

The former edition checked the divisor recurrence through n = 40 and
point membership for n = 6 and 28. It left out the general recurrence
and both directions of the proposed criterion for membership.

Stated here: for every natural n > 1, Touchard's recurrence holds and
P = (n : n^2 : 1) satisfies the equation of E_n exactly when n is perfect.
Here sig is the sum of positive divisors, and perfect means sig(n) = 2n.
All sums use 1 <= k < n, so natural subtraction n-k is exact. The
recurrence is multiplied by sig(n) to avoid division. The equation in
the affine chart with last coordinate 1 uses integer arithmetic, equivalent
to testing the same rational point over the rationals.

Not stated here: the triviality of rational torsion, the infinite order of
P for perfect n, and the open-ended request for other properties. The
membership criterion alone gives no group-law or order calculation.

Earlier work. Jacques Touchard, On prime numbers and perfect numbers
(1953, https://oeis.org/A000385/a000385.pdf), gives the recurrence.
The question derives membership for perfect numbers. Chris Wuthrich
points out the converse in his MathOverflow comment of 2020-09-22.
Genbox supplied the finite statement in PR 86578 and attempted a finite
proof in PR 90794, and zarnab222-dev supplied the accepted finite proof
in PR 86921 (all 2026-11-29). UberMetroid in PR 149293 (2026-11-30)
and astrosumit-051 in PR 223561 (2026-12-07) shortened the finite proof.
jswiergo raised the omitted conjecture in issue 122096 (2026-11-29),
confirmed by poyih (2026-12-03) and eltociear (2026-12-25).
The result is already published. Only this Lean statement and its Lean
proof are claimed here.
-/

namespace OMA.S_mo_372258_c2

def sig (k : ℕ) : ℤ := ∑ d ∈ Nat.divisors k, (d : ℤ)

def a (n : ℕ) : ℤ := ∑ k ∈ Finset.Ico 1 n, 9 * sig k * sig (n - k)

def b (n : ℕ) : ℤ := ∑ k ∈ Finset.Ico 1 n, 30 * (k : ℤ) ^ 2 * sig k * sig (n - k)

theorem main : ∀ n : ℕ, 2 ≤ n →
    ((n : ℤ) ^ 2 * ((n : ℤ) - 1) * sig n =
      6 * ∑ k ∈ Finset.Ico 1 n, (3 * (n : ℤ) ^ 2 - 10 * (k : ℤ) ^ 2) * sig k * sig (n - k)) ∧
    (((n : ℤ) ^ 2) ^ 2 = (n : ℤ) ^ 3 + (n : ℤ) ^ 2 * a n - b n ↔ sig n = 2 * (n : ℤ)) := by
  sorry

end OMA.S_mo_372258_c2
