-- corrects: oeis-a279878
import Mathlib

/-!
# A279878, corrected edition: x-axis of Rule 213 from the origin to the right edge, in base 10

Source: https://oeis.org/A279878 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Dec 2016.
Credit: corrected version by @Masquer; the definitions are those of the former edition
by @longling12.

The entry: "Binary representation of the x-axis, from the origin to the right edge, of the n-th
stage of growth of the two-dimensional cellular automaton defined by "Rule 213", based on the
5-celled von Neumann neighborhood." It is "Initialized with a single black (ON) cell at stage
zero." Barker's conjectures there: "a(n) = 111*a(n-2)-1110*a(n-4)+1000*a(n-6) for n>6." and
"G.f.: (1 +x -101*x^2 -100*x^3 +11100*x^4 -111000*x^6 +100000*x^8) /
((1 -x)*(1 +x)*(1 -10*x)*(1 +10*x)*(1 -10*x^2))."

Formalization notes. Stage zero has one ON cell at the origin. The rule updates the whole
integer plane using bit c + 2s of 213, with s the number of ON cells among the four orthogonal
neighbours and c the centre. The cells (0, 0), ..., (n, 0) of stage n are read as decimal digits
with the origin most significant (the entry's "binary representation" is this string of zeros
and ones written as a decimal numeral). The sequence
starts at index 0. The generating function is cross-multiplied in ℤ⟦X⟧.

What changed. The former edition took the recurrence for all n > 6, as printed. That fails at n
= 8 (a(8) = 111110000, while 111*a(6) - 1110*a(4) + 1000*a(2) = 111010000) and contradicts the
printed generating function, whose numerator has degree 8. Here the recurrence is asked for n >
8, the range that the generating function gives. The generating function is unchanged.
-/

namespace OMA.S_oeis_a279878_c2

open PowerSeries

def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | n + 1, x, y => Nat.testBit 213 ((state n x y).toNat + 2 *
      ((state n (x - 1) y).toNat + (state n (x + 1) y).toNat +
       (state n x (y - 1)).toNat + (state n x (y + 1)).toNat))

def a (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), ((state n (j : ℤ) 0).toNat : ℤ) * 10 ^ (n - j)

theorem main :
    (∀ n : ℕ, 8 < n → a n = 111 * a (n - 2) - 1110 * a (n - 4) + 1000 * a (n - 6)) ∧
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 10 * X ^ 2)) =
      (1 + X - 101 * X ^ 2 - 100 * X ^ 3 + 11100 * X ^ 4 - 111000 * X ^ 6
        + 100000 * X ^ 8 : PowerSeries ℤ)) := by
  sorry

end OMA.S_oeis_a279878_c2
