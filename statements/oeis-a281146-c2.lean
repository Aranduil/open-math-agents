-- corrects: oeis-a281146
import Mathlib

/-!
# A281146, corrected edition: x-axis of Rule 515 from the origin to the right edge

Source: https://oeis.org/A281146 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Feb 22 2017.
Credit: corrected version by @Masquer; the definitions are those of the former edition
by @longling12.

The entry: "Binary representation of the x-axis, from the origin to the right edge, of the n-th
stage of growth of the two-dimensional cellular automaton defined by "Rule 515", based on the
5-celled von Neumann neighborhood." It is "Initialized with a single black (ON) cell at stage
zero." Barker's conjectures there: "a(n) = 100*(10^n - 1) / 99 for n>1 and even.",
"a(n) = 100*(10^n - 10) / 99 for n>1 and odd.", "a(n) = 10*a(n-1) + a(n-2) - 10*a(n-3) for n>2."
and "G.f.: (1 - x^2 + 100*x^4) / ((1 - x)*(1 + x)*(1 - 10*x))."

Formalization notes. Stage zero has one ON cell at the origin. The rule updates the whole
integer plane using bit c + 2s of 515, with s the number of ON cells among the four orthogonal
neighbours and c the centre. The cells (0, 0), ..., (n, 0) of stage n are read as decimal digits
with the origin most significant (the entry's "binary representation" is this string of zeros
and ones written as a decimal numeral). The sequence starts at index 0. The generating function
is cross-multiplied in ℤ⟦X⟧.

What changed. The former edition took the recurrence for all n > 2, as printed. That fails at
n = 4 (a(4) = 10100, while 10*a(3) + a(2) - 10*a(1) = 10000), and it contradicts the printed
generating function, whose numerator has degree 4. Here the recurrence is asked for n > 4, the
range that the generating function gives. The two closed forms and the generating function are
unchanged.
-/

namespace OMA.S_oeis_a281146_c2

open PowerSeries

def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | n + 1, x, y => Nat.testBit 515 ((state n x y).toNat + 2 *
      ((state n (x - 1) y).toNat + (state n (x + 1) y).toNat +
       (state n x (y - 1)).toNat + (state n x (y + 1)).toNat))

def a (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), ((state n (j : ℤ) 0).toNat : ℤ) * 10 ^ (n - j)

theorem main :
    (∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℚ) = 100 * (10 ^ n - 1) / 99) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℚ) = 100 * (10 ^ n - 10) / 99) ∧
    (∀ n : ℕ, 4 < n → a n = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3)) ∧
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X)) =
      (1 - X ^ 2 + 100 * X ^ 4 : PowerSeries ℤ)) := by
  sorry

end OMA.S_oeis_a281146_c2
