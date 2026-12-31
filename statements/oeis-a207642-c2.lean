-- corrects: oeis-a207642
import Mathlib

/-!
# A207642: distinct partitions with max <= 1 + 2*min, with the index of the data

Source: https://oeis.org/A207642 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition by
@Mapika.

A207642 (offset 0): "Expansion of g.f.: Sum_{n>=0} x^n * Product_{k=0..n-1} (1 + x^(n+k))";
data 1, 1, 2, 1, 2, 2, 2, 3, 3, 2, 4, ...
Comment of the entry (Clark Kimberling, Apr 16 2014): "Conjecture: a(n) is the number of
partitions p of n into distinct parts such that max(p) <= 1 + 2*min(p), for n >= 1".

Formalization notes.
* `a n` is the coefficient of `x^n` in `Sum_{k>=0} x^k * Product_{j=0..k-1} (1 + x^(k+j))`.
  The summand with index `k` has no monomial of degree `< k`, so the coefficient of `x^n` in the
  full series equals the coefficient of `x^n` in the finite sum over `k = 0..n`, computed in
  `Polynomial ℕ`.
* A partition of `n` into distinct parts is a `p : Nat.Partition n` with `p.parts.Nodup`.
  For `n ≥ 1` the partition is nonempty, and `max(p) <= 1 + 2*min(p)` is equivalent to
  `x ≤ 1 + 2*y` for all parts `x, y`, which is how it is written here.

What changed. The former edition stated the comment with the printed index, and that fails
against the data: there is one such partition of 2 (the partition 2), while a(2) = 2. The
partition counts for n = 2, 3, 4, 5, 6 are 1, 2, 2, 2, 3 (for n = 6: the partitions 6, 4+2 and
3+2+1), which are a(3), a(4), a(5), a(6), a(7). This edition states the identity with the index
that the data obey, the corrected form named by the project's review of the former edition:
the number of these partitions of n is a(n+1), for every n >= 2. (At n = 1 the shifted form
fails too: there is one partition, while a(2) = 2.)
-/

namespace OMA.S_oeis_a207642_c2

open Polynomial

/-- A207642: coefficient of `x^n` in `Sum_{k>=0} x^k * Product_{j=0..k-1} (1 + x^(k+j))`
(the summands with `k > n` do not contribute to this coefficient). -/
noncomputable def a (n : ℕ) : ℕ :=
  (∑ k ∈ Finset.range (n + 1), (X : ℕ[X]) ^ k * ∏ j ∈ Finset.range k, (1 + X ^ (k + j))).coeff n

/-- The number of partitions of `n` into distinct parts with `max ≤ 1 + 2 * min`. -/
def b (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n =>
    p.parts.Nodup ∧ ∀ x ∈ p.parts, ∀ y ∈ p.parts, x ≤ 1 + 2 * y)).card

/-- Kimberling's identity with the index shifted by one: `a(n+1) = b(n)` for `n ≥ 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → a (n + 1) = b n := by
  sorry

end OMA.S_oeis_a207642_c2
