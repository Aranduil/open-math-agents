-- corrects: oeis-a070057
import Mathlib

/-!
# A070057: the generating function of the Bottleneck-Monge numbers for 9 rows

Source: https://oeis.org/A070057
Credit: @pankajarm

A070057 (512, 7935, 77950, 597725, ..., offset 1) is named "Number of Bottleneck-Monge matrices with 9 rows". Its formula section
says "a(N) = a(9, N), where a(P, N) is defined recursively in A070050" and has the conjecture of Colin Barker (2017-09-10):

  G.f.: x*(512 - 9985*x + 96161*x^2 - 607903*x^3 + 2821517*x^4 - 10164757*x^5 + 29260931*x^6 - 68263237*x^7 +
  129682732*x^8 - 200278047*x^9 + 249653465*x^10 - 247990203*x^11 + 192418577*x^12 - 113113161*x^13 + 48011519*x^14 -
  13562349*x^15 + 2175308*x^16 - 131072*x^17) / ((1 - x)*(1 - 2*x)^17) (conjectured).

This edition proves the conjecture for the numbers a(9, N) of that recursion (A070050, formula section):

  a(P, N) = 1 + Sum_{n=1..N, p=1..P} (C(N, n) * C(P, p) * K(p, n)), where K(p, n) = Sum_{i=1..n} (T(p, n, i)),
  T(1, n, 1) = 1, T(1, n, i) = 0 for i > 1, and T(p, n, i) = Sum_{j=i..n, k=1..i} T(p-1, j, k).

Correction. The name of the entry stands for the matrices A over {0, 1} with the inequality printed in its comment,
max(A[i,l], A[j,k]) <= max(A[i,k], A[j,l]) for i < j and k < l. Read this way the conjecture is false: this edition proves that
there are 9728 such matrices for N = 2, where the entry lists 7935, and that their generating function is not the conjectured
one. The edition oeis-a070057 counts these matrices, and this is its disproof. The inequality and the recursion do not agree: for
two rows and two columns the inequality leaves 13 matrices and the entry lists a(2, 2) = 12. The listed numbers and the
conjectured generating function are those of the recursion, and for these the conjecture is true. This edition doesn't claim
that the numbers of the recursion count matrices.

Earlier work. @jswiergo pointed out the mismatch with the data (issue 111630 of lefttosolve2/open-math-agents, 2026-11-29).
In comments there of 2026-11-30, @K0-3A found that the listed numbers come from the recursion of A070050 and that two rows and
two columns give 13 matrices against the listed 12, and @tox5tox5 proposed to define a by this recursion.
We found no earlier proof of the generating function.
-/

namespace OMA.S_oeis_a070057_c2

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
noncomputable def denominator : PowerSeries ℤ := (1 - X) * (1 - 2 * X) ^ 17

open PowerSeries in
/-- The numerator of the conjectured generating function. -/
noncomputable def numerator : PowerSeries ℤ :=
  X * (512 - 9985 * X + 96161 * X ^ 2 - 607903 * X ^ 3 + 2821517 * X ^ 4 - 10164757 * X ^ 5 + 29260931 * X ^ 6 -
    68263237 * X ^ 7 + 129682732 * X ^ 8 - 200278047 * X ^ 9 + 249653465 * X ^ 10 - 247990203 * X ^ 11 +
    192418577 * X ^ 12 - 113113161 * X ^ 13 + 48011519 * X ^ 14 - 13562349 * X ^ 15 + 2175308 * X ^ 16 -
    131072 * X ^ 17)

/-- The generating function `∑ N ≥ 1, a(9, N) x ^ N` of the listed numbers is the conjectured rational function (written
without a fraction), and the first terms of A070057 follow. The matrices with the printed inequality have other numbers:
there are 9728 of them for `N = 2`, and their generating function is not the conjectured one. -/
theorem main :
    (PowerSeries.mk fun N => if N = 0 then 0 else (a 9 N : ℤ)) * denominator = numerator ∧
    (List.range 8).map (fun N => a 9 (N + 1)) =
      [512, 7935, 77950, 597725, 3887592, 22418665, 117789230, 574209267] ∧
    count 9 2 = 9728 ∧ count 9 2 ≠ a 9 2 ∧
    (PowerSeries.mk fun N => if N = 0 then 0 else (count 9 N : ℤ)) * denominator ≠ numerator := by
  sorry

end OMA.S_oeis_a070057_c2
