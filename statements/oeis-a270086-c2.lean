-- corrects: oeis-a270086
import Mathlib

/-!
# A270086: First differences of number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by 'Rule 65', based on the 5-celled von Neumann neighborhood.

Status: false as stated (the recurrence, claimed for n > 7, fails at n = 9: a(9) = -287 while the right side is -291; it holds from n = 10 on, as the generating function implies), kept as the target of a disproof. The closed forms and the generating function agree with the automaton.

Source: https://oeis.org/A270086

Conjectures from Colin Barker, Mar 11 2016, stated below as one conjunction:
* a(n) = 2+(-1)^n+4*n+4*(-1)^n*n^2 for n>4.
* a(n) = 4*n^2+4*n+3 for n>4 and even.
* a(n) = -4*n^2+4*n+1 for n>4 and odd.
* a(n) = -a(n-1)+2*a(n-2)+2*a(n-3)-a(n-4)-a(n-5) for n>7.
* G.f.: (3+4*x+26*x^2-4*x^3-x^4+4*x^5+4*x^6-8*x^7+4*x^9) / ((1-x)^2*(1+x)^3).

Conventions (as in Wolfram's numbering and the OEIS program, and as in the merged statement of A270683):
the automaton runs on the integer lattice Z^2, starting from one ON cell at (0, 0) on an all-OFF background,
and the rule is applied to every cell at each step: the new value of a cell is bit c + 2s of the code, where
c is its old value and s the number of ON cells among its four neighbours. `onCount 65 t` is the number of ON
cells in the square [-t, t] x [-t, t] after t steps (the n-th term of A269782). Offset 0.
The definition below reproduces every term listed in the OEIS entry.

What changed in this edition: only the range of the recurrence, from `7 < n` as printed to `9 < n`. In the printed
range the recurrence fails at n = 9, where it gives -291, while a(9) = -287. The generating function has a
numerator of degree 9, so it gives the recurrence exactly from n = 10 on. Everything else is as in the former edition.

This is a formalization of a known correction, not a new result: @pankajarm opened a pull request with a statement and
proof of a corrected edition (since closed), https://github.com/lefttosolve2/open-math-agents/pull/404138.
-/

namespace OMA.S_oeis_a270086_c2

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- The number of ON cells in the square `[-t, t] × [-t, t]` after `t` steps. -/
def onCount (code t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
    if cell code t ((i : ℤ) - t) ((j : ℤ) - t) then 1 else 0

/-- A270086(n). -/
def a (n : ℕ) : ℤ :=
  (onCount 65 (n + 1) : ℤ) - onCount 65 n

open PowerSeries in
theorem main :
    (∀ n : ℕ, 4 < n → (a n : ℚ) = 2 + (-1) ^ n + 4 * n + 4 * (-1) ^ n * n ^ 2) ∧
    (∀ n : ℕ, 4 < n → Even n → (a n : ℚ) = 4 * n ^ 2 + 4 * n + 3) ∧
    (∀ n : ℕ, 4 < n → Odd n → (a n : ℚ) = -4 * n ^ 2 + 4 * n + 1) ∧
    (∀ n : ℕ, 9 < n → (a n : ℚ) = -a (n - 1) + 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4) - a (n - 5)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X)^2 * (1 + X)^3 : PowerSeries ℚ) = 3 + 4 * X + 26 * X ^ 2 - 4 * X ^ 3 - X ^ 4 + 4 * X ^ 5 + 4 * X ^ 6 - 8 * X ^ 7 + 4 * X ^ 9) := by
  sorry

end OMA.S_oeis_a270086_c2
