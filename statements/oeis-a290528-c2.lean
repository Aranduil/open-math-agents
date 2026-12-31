-- corrects: oeis-a290528
import Mathlib

/-!
# A290528, corrected edition: diagonal of Rule 833 from the origin to the corner

Source: https://oeis.org/A290528 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Aug 05 2017.
Credit: corrected version by @Masquer; the definitions are those of the former edition of
this problem in the project.

The entry: "Decimal representation of the diagonal from the origin to the corner of the n-th
stage of growth of the two-dimensional cellular automaton defined by "Rule 833", based on the
5-celled von Neumann neighborhood." It is "Initialized with a single black (ON) cell at stage
zero." Barker's conjectures there: "G.f.: (1 - 2*x^2 + 10*x^3 - 28*x^4 + 48*x^6 - 32*x^7) /
((1 - x)*(1 - 2*x)*(1 + 2*x)*(1 - 2*x^2)).", "a(n) = 2^(n/2) - 1 for n>2 and even.",
"a(n) = 2^(n+1) - 1 for n>2 and odd." and
"a(n) = a(n-1) + 6*a(n-2) - 6*a(n-3) - 8*a(n-4) + 8*a(n-5) for n>4."

Formalization notes. The automaton runs on the integer lattice, starting from one ON cell at
(0, 0) on an all-OFF background; the new value of a cell is bit c + 2s of 833, with c its old
value and s the number of ON cells among its four neighbours. The cells (0, 0), ..., (n, n) of
stage n are read as binary digits with the origin most significant. The sequence starts at
index 0. The generating function is cross-multiplied in ℚ⟦X⟧; in the even closed form n / 2 is
the quotient of natural numbers.

What changed. The former edition took the recurrence for all n > 4, as printed. That fails at
n = 6 and n = 7 (a(6) = 7 against -41, a(7) = 255 against 287), and it contradicts the printed
generating function, whose numerator has degree 7. Here the recurrence is asked for n > 7, the
range that the generating function gives. The generating function and the two closed forms are
unchanged.
-/

namespace OMA.S_oeis_a290528_c2

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat +
      2 * ((cell code t (i + 1) j).toNat + (cell code t (i - 1) j).toNat +
        (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A290528(n): the number whose binary digits, from most to least significant, are the states
after n steps of the cells (0, 0), (1, 1), ..., (n, n). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 833 n k k then (2 : ℤ) ^ (n - k) else 0

open PowerSeries in
theorem main :
    (PowerSeries.mk (fun n => (a n : ℚ)) *
        ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2) : PowerSeries ℚ) =
      1 - 2 * X ^ 2 + 10 * X ^ 3 - 28 * X ^ 4 + 48 * X ^ 6 - 32 * X ^ 7) ∧
    (∀ n : ℕ, 2 < n → Even n → (a n : ℚ) = 2 ^ (n / 2) - 1) ∧
    (∀ n : ℕ, 2 < n → Odd n → (a n : ℚ) = 2 ^ (n + 1) - 1) ∧
    (∀ n : ℕ, 7 < n → (a n : ℚ) =
      a (n - 1) + 6 * a (n - 2) - 6 * a (n - 3) - 8 * a (n - 4) + 8 * a (n - 5)) := by
  sorry

end OMA.S_oeis_a290528_c2
