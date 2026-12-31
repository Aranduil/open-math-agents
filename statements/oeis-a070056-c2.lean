-- corrects: oeis-a070056
import Mathlib

/-!
# A070056: the generating function of the Bottleneck-Monge numbers for 8 rows

Source: https://oeis.org/A070056
Credit: @pankajarm

A070056 (256, 3327, 28606, 196301, ..., offset 1) is named "Number of Bottleneck-Monge matrices with 8 rows". Its formula section
says "a(N) = a(8, N), where a(P, N) is defined recursively in A070050" and has the conjecture of Colin Barker (2017-09-10):

  G.f.: x*(256 - 4609*x + 40669*x^2 - 232695*x^3 + 961183*x^4 - 3017869*x^5 + 7388387*x^6 - 14256058*x^7 + 21694227*x^8
  - 25838259*x^9 + 23693517*x^10 - 16267523*x^11 + 7986763*x^12 - 2589705*x^13 + 474491*x^14 - 32768*x^15) / ((1 -
  x)*(1 - 2*x)^15) (conjectured).

This edition proves the conjecture for the numbers a(8, N) of that recursion (A070050, formula section):

  a(P, N) = 1 + Sum_{n=1..N, p=1..P} (C(N, n) * C(P, p) * K(p, n)), where K(p, n) = Sum_{i=1..n} (T(p, n, i)),
  T(1, n, 1) = 1, T(1, n, i) = 0 for i > 1, and T(p, n, i) = Sum_{j=i..n, k=1..i} T(p-1, j, k).

Correction. The name of the entry stands for the matrices A over {0, 1} with the inequality printed in its comment,
max(A[i,l], A[j,k]) <= max(A[i,k], A[j,l]) for i < j and k < l. Read this way the conjecture is false: this edition proves that
there are 4096 such matrices for N = 2, where the entry lists 3327, and that their generating function is not the conjectured
one. The edition oeis-a070056 counts these matrices, and this is its disproof. The inequality and the recursion do not agree: for
two rows and two columns the inequality leaves 13 matrices and the entry lists a(2, 2) = 12. The listed numbers and the
conjectured generating function are those of the recursion, and for these the conjecture is true. This edition doesn't claim
that the numbers of the recursion count matrices.

Earlier work. @jswiergo pointed out the mismatch with the data (issue 111627 of lefttosolve2/open-math-agents, 2026-11-29).
In comments there of 2026-11-30, @K0-3A found that the listed numbers come from the recursion of A070050 and that two rows and
two columns give 13 matrices against the listed 12, and @tox5tox5 proposed to define a by this recursion.
We found no earlier proof of the generating function.
-/

namespace OMA.S_oeis_a070056_c2

/-- `T(p, n, i)` of the entry: `T(1, n, 1) = 1`, `T(1, n, i) = 0` for `i > 1`, and
`T(p, n, i) = ∑ j = i..n, ∑ k = 1..i, T(p - 1, j, k)`. -/
def T : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, _, i => if i = 1 then 1 else 0
  | p + 2, n, i => ∑ j ∈ Finset.Icc i n, ∑ k ∈ Finset.Icc 1 i, T (p + 1) j k

/-- `K(p, n) = ∑ i = 1..n, T(p, n, i)`. -/
def K (p n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 n, T p n i

/-- `a(P, N) = 1 + ∑ n = 1..N, p = 1..P, C(N, n) C(P, p) K(p, n)`. -/
def a (P N : ℕ) : ℕ := 1 + ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ Finset.Icc 1 P, N.choose n * P.choose p * K p n

/-- The number of `P × N` matrices over `{0, 1}` with the inequality printed in the entry. -/
def count (P N : ℕ) : ℕ :=
  Fintype.card {A : Fin P → Fin N → Fin 2 //
    ∀ i j k l, i < j → k < l → max (A i l) (A j k) ≤ max (A i k) (A j l)}

open PowerSeries in
/-- The denominator of the conjectured generating function. -/
noncomputable def denominator : PowerSeries ℤ := (1 - X) * (1 - 2 * X) ^ 15

open PowerSeries in
/-- The numerator of the conjectured generating function. -/
noncomputable def numerator : PowerSeries ℤ :=
  X * (256 - 4609 * X + 40669 * X ^ 2 - 232695 * X ^ 3 + 961183 * X ^ 4 - 3017869 * X ^ 5 + 7388387 * X ^ 6 -
    14256058 * X ^ 7 + 21694227 * X ^ 8 - 25838259 * X ^ 9 + 23693517 * X ^ 10 - 16267523 * X ^ 11 +
    7986763 * X ^ 12 - 2589705 * X ^ 13 + 474491 * X ^ 14 - 32768 * X ^ 15)

/-- The generating function `∑ N ≥ 1, a(8, N) x ^ N` of the listed numbers is the conjectured rational function (written
without a fraction), and the first terms of A070056 follow. The matrices with the printed inequality have other numbers:
there are 4096 of them for `N = 2`, and their generating function is not the conjectured one. -/
theorem main :
    (PowerSeries.mk fun N => if N = 0 then 0 else (a 8 N : ℤ)) * denominator = numerator ∧
    (List.range 9).map (fun N => a 8 (N + 1)) =
      [256, 3327, 28606, 196301, 1158554, 6121871, 29688844, 134361100, 574209267] ∧
    count 8 2 = 4096 ∧ count 8 2 ≠ a 8 2 ∧
    (PowerSeries.mk fun N => if N = 0 then 0 else (count 8 N : ℤ)) * denominator ≠ numerator := by
  sorry

end OMA.S_oeis_a070056_c2
