-- corrects: oeis-a287193
import Mathlib

/-!
# A287193: Barker's conjectures for the diagonal of Rule 253, with the range of the recurrence

Source: https://oeis.org/A287193 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition by
@longling12.

A287193 (offset 0): "Decimal representation of the diagonal from the origin to the corner of the
n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 253", based on
the 5-celled von Neumann neighborhood"; data 1, 1, 0, 7, 24, 31, 96, 127, 384, 511, 1536, ...
Conjectures of the entry (Colin Barker, Nov 22 2017):
"G.f.: (1 + x - 5*x^2 + 2*x^3 + 28*x^4 - 24*x^6) / ((1 - x)*(1 + x)*(1 - 2*x)*(1 + 2*x))",
"a(n) = (1/4)*(-2 + (-2)^n + 2*(-1)^n + 5*2^n) for n>2",
"a(n) = 5*a(n-2) - 4*a(n-4) for n>4".

Formalization notes.
* Rule 253 is Wolfram's outer totalistic code on the 5-cell von Neumann neighborhood: the next
  state of a cell is bit c + 2*s of 253, where c is its state and s the number of ON orthogonal
  neighbors. At stage 0 only the origin of Z^2 is ON; every stage updates all cells of Z^2.
* a(n) reads the diagonal cells (0, 0), ..., (n, n) of stage n as binary digits, (0, 0) most
  significant, as the name and the data of the entry do.
* The closed form is stated over Q, the recurrence over Z, and the generating function as
  A(x) * D(x) = N(x) in the power series over Z.

What changed. The recurrence is printed "for n>4", and with the data of the entry it fails at
n = 6: a(6) = 96, while 5*a(4) - 4*a(2) = 5*24 - 4*0 = 120. It also contradicts the printed
generating function, whose numerator has degree 6. This edition states the recurrence for n > 6,
the range named by the project's review of the former edition (127 = 5*31 - 4*7,
384 = 5*96 - 4*24, 511 = 5*127 - 4*31, ...). The generating function and the closed form are
those of the entry, unchanged.
-/

namespace OMA.S_oeis_a287193_c2

open PowerSeries

/-- One step of the two-dimensional outer totalistic Rule 253 on the von Neumann neighborhood. -/
def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 253 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))

/-- Stage n of Rule 253 started from a single ON cell at the origin. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)

/-- A287193(n): the diagonal cells (0, 0)..(n, n) of stage n read in binary. -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n (i : ℤ) (i : ℤ)).toNat * 2 ^ (n - i)

/-- Barker's generating function, closed form (n > 2), and recurrence (n > 6) for A287193. -/
theorem main :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
      1 + X - 5 * X ^ 2 + 2 * X ^ 3 + 28 * X ^ 4 - 24 * X ^ 6 ∧
    (∀ n : ℕ, 2 < n →
      (a n : ℚ) = (1 / 4 : ℚ) * (-2 + (-2 : ℚ) ^ n + 2 * (-1 : ℚ) ^ n + 5 * 2 ^ n)) ∧
    (∀ n : ℕ, 6 < n → (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4)) := by
  sorry

end OMA.S_oeis_a287193_c2
