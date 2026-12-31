-- corrects: oeis-a287199
import Mathlib

/-!
# A287199: Barker's conjectures for the diagonal of Rule 259, with their ranges

Source: https://oeis.org/A287199 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition by
@longling12.

A287199 (offset 0): "Decimal representation of the diagonal from the origin to the corner of the
n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 259", based on
the 5-celled von Neumann neighborhood"; data 1, 3, 4, 3, 16, 15, 64, 63, 256, 255, 1024, ...
Conjectures of the entry (Colin Barker, May 25 2017):
"G.f.: (1 + 3*x - x^2 - 12*x^3 + 12*x^5) / ((1 - x)*(1 + x)*(1 - 2*x)*(1 + 2*x))",
"a(n) = 2^n for n>1 and even", "a(n) = 2^(n-1) - 1 for n odd",
"a(n) = 5*a(n-2) - 4*a(n-4) for n>3".

Formalization notes.
* Rule 259 is the outer totalistic code on the 5-cell von Neumann neighborhood: the next state
  of a cell is bit c + 2*s of 259, where c is its state and s the number of ON orthogonal
  neighbors. At stage 0 only the origin of Z^2 is ON; every stage updates all cells of Z^2.
* a(n) reads the diagonal cells (0, 0), ..., (n, n) of stage n as binary digits, (0, 0) most
  significant, as the name and the data of the entry do.
* The generating function is stated as A(x) * D(x) = N(x) in the power series over Z.

What changed. Two ranges. The line for odd n fails at n = 1 with the data of the entry
(a(1) = 3, while 2^0 - 1 = 0), and the recurrence printed "for n>3" fails at n = 5
(a(5) = 15, while 5*a(3) - 4*a(1) = 15 - 12 = 3); it also contradicts the printed generating
function, whose numerator has degree 5. This edition states the odd line for odd n > 1 and the
recurrence for n > 5, the ranges named by the project's review of the former edition
(64 = 5*16 - 4*4, 63 = 5*15 - 4*3, 256 = 5*64 - 4*16, ...). The generating function and the
line for even n are those of the entry, unchanged.
-/

namespace OMA.S_oeis_a287199_c2

open PowerSeries

/-- One step of the 2D outer-totalistic cellular automaton with code 259
on the 5-cell von Neumann neighborhood. -/
def step (g : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 259 ((g x y).toNat + 2 *
    ((g (x - 1) y).toNat + (g (x + 1) y).toNat + (g x (y - 1)).toNat + (g x (y + 1)).toNat))

/-- Stage `n` of the automaton on `ℤ × ℤ` started from a single ON cell at `(0, 0)`. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)

/-- `A287199(n)`: diagonal cells `(0, 0)..(n, n)` at stage `n` interpreted in base 2. -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n (i : ℤ) (i : ℤ)).toNat * 2 ^ (n - i)

theorem main :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
      1 + 3 * X - X ^ 2 - 12 * X ^ 3 + 12 * X ^ 5 ∧
    (∀ n : ℕ, 1 < n → n % 2 = 0 → a n = 2 ^ n) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 1 → a n = 2 ^ (n - 1) - 1) ∧
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4)) := by
  sorry

end OMA.S_oeis_a287199_c2
