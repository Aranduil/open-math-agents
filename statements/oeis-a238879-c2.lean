-- corrects: oeis-a238879
import Mathlib

/-!
# A238879: row sums of the generalized ballot numbers, with the indices of the data

Source: https://oeis.org/A238879 (the triangle: https://oeis.org/A238762); OEIS Foundation,
CC BY-SA 4.0.
Credit: corrected version by @Masquer; the definitions are those of the former edition by
@agchua.

A238879 (offset 0): "Row sums of the triangle of generalized ballot numbers A238762"; data
1, 1, 2, 5, 5, 21, 14, 84, 42, 330, 132, 1287, ...
Formula line of the entry (Ralf Stephan, Mar 14 2014):
"a(2n) = A000108(n), a(2n+1) = A002054(n) (conjectured)".

Formalization notes.
* Definition of A238762, from its formula section: "T(0, 0) = 1; T(p, q) = 0 if p < 0 or p > q;
  T(p, q) = T(p-2, q) + (q mod 2) T(p-1, q-1) + T(p, q-2)". Row q of the triangle is
  T(0, q), ..., T(q, q), and a(q) is its sum. Below p and q are natural numbers: a term
  T(p-2, q) with p < 2 or T(p-1, q-1) with p = 0 has a negative first argument, and a term
  T(p, q-2) with q < 2 has p > q-2, so these terms are 0 by the rule above and are written as 0.
* A000108 is the sequence of Catalan numbers with offset 0, Mathlib's `catalan`.
* A002054(m) = binomial(2m+1, m-1) has offset 1 (1, 5, 21, 84, ...).

What changed. The former edition stated the line with the printed indices, which are one too low
against the data of the entry: a(2) = 2 while A000108(1) = 1, and a(3) = 5 while A002054(1) = 1.
This edition states the line with the indices that the data obey, the shifted form named by the
former edition's own notes and by the project's review of it: a(2n) = A000108(n+1) and
a(2n+1) = A002054(n+1), for every n >= 0 (a(0) = 1 = A000108(1), a(1) = 1 = A002054(1),
a(4) = 5 = A000108(3), a(5) = 21 = A002054(3)). The index n+1 of A002054 is at least 1, its
offset, so the former restriction n >= 1 of the second part is no longer needed.
-/

namespace OMA.S_oeis_a238879_c2

/-- A238762: the generalized ballot numbers T(p, q), 0 ≤ p ≤ q (and 0 for p > q). -/
def T (p q : ℕ) : ℕ :=
  if p = 0 ∧ q = 0 then 1
  else if q < p then 0
  else (if _h : 2 ≤ p then T (p - 2) q else 0) +
    q % 2 * (if _h : 1 ≤ p then T (p - 1) (q - 1) else 0) +
    (if _h : 2 ≤ q then T p (q - 2) else 0)
termination_by p + q
decreasing_by all_goals omega

/-- A238879: the row sums of A238762. -/
def a (n : ℕ) : ℕ := ∑ p ∈ Finset.range (n + 1), T p n

/-- A002054: binomial(2m+1, m-1), offset 1. -/
def A002054 (m : ℕ) : ℕ := Nat.choose (2 * m + 1) (m - 1)

/-- The conjecture with the indices of the data: a(2n) = A000108(n+1) and
a(2n+1) = A002054(n+1). -/
theorem main : (∀ n : ℕ, a (2 * n) = catalan (n + 1)) ∧
    (∀ n : ℕ, a (2 * n + 1) = A002054 (n + 1)) := by
  sorry

end OMA.S_oeis_a238879_c2
