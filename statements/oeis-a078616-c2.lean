-- corrects: oeis-a078616
import Mathlib

/-!
# A078616: the signed count of ones in distinct partitions, with the index of the data

Source: https://oeis.org/A078616 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition by
@Mapika.

A078616 (offset 0): "a(n) = Sum_{k=0..n} A010815(k)"; data 1, 0, -1, -1, -1, 0, 0, 1, 1, ...
Comment of the entry (George Beck, May 05 2017): "a(n) = (Number of ones in the distinct
partitions of n with an odd number of parts) - (number of ones in the distinct partitions of n
with an even number of parts) (conjectured)".

Formalization notes.
* A010815(k) is the coefficient of `q^k` in `Product_{m>=1} (1 - q^m)` (offset 0). Factors with
  `m > k` do not change that coefficient, so `A010815 k` is computed as the coefficient of `X^k`
  in `Product_{m=1..k} (1 - X^m)` in `Polynomial ℤ`. Then `a n = Sum_{k=0..n} A010815 k`
  reproduces the data of the entry.
* A distinct partition of `n` is a `p : Nat.Partition n` with `p.parts.Nodup`; its number of
  parts is `Multiset.card p.parts` and its number of ones is `p.parts.count 1` (0 or 1 for a
  distinct partition). The two counts are natural numbers and their difference is taken in `ℤ`.

What changed. The former edition stated the comment with the printed index, and that fails at
once: a(0) = 1, while the partition of 0 has no ones. The printed comment is off by one: the
only distinct partition of 1 has an odd number of parts and one 1, which gives 1 = a(0); for
n = 3 the partitions 3 and 2+1 give -1 = a(2); for n = 6 the partitions 5+1 and 3+2+1 give
-1 + 1 = 0 = a(5). This edition states the identity with the index that the data obey, the
corrected form named by the project's review of the former edition:
a(n-1) = (ones, odd number of parts) - (ones, even number of parts), for every n >= 1.
-/

namespace OMA.S_oeis_a078616_c2

open Polynomial

/-- A010815: coefficient of `q^k` in `Product_{m>=1} (1 - q^m)`. -/
noncomputable def A010815 (k : ℕ) : ℤ :=
  (∏ m ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (m + 1))).coeff k

/-- A078616. -/
noncomputable def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), A010815 k

/-- Number of ones in the distinct partitions of `n` with an odd number of parts. -/
def onesOdd (n : ℕ) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n =>
    p.parts.Nodup ∧ Odd (Multiset.card p.parts)), p.parts.count 1

/-- Number of ones in the distinct partitions of `n` with an even number of parts. -/
def onesEven (n : ℕ) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n =>
    p.parts.Nodup ∧ Even (Multiset.card p.parts)), p.parts.count 1

/-- George Beck's identity with the index shifted by one: a(n-1) is the signed count of ones in
the distinct partitions of n. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a (n - 1) = (onesOdd n : ℤ) - onesEven n := by
  sorry

end OMA.S_oeis_a078616_c2
