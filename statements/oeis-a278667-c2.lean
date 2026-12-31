-- corrects: oeis-a278667
import Mathlib

/-!
# A278667, corrected edition: x-axis of Rule 62 from the origin to the right edge

Source: https://oeis.org/A278667 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Nov 26 2016.
Credit: corrected version by @Masquer; the definitions are those of the former edition
by @longling12.

The entry: "Decimal representation of the x-axis, from the origin to the right edge, of the n-th
stage of growth of the two-dimensional cellular automaton defined by "Rule 62", based on the
5-celled von Neumann neighborhood." It is "Initialized with a single black (ON) cell at stage
zero." Barker's conjectures there: "a(n) = 2*a(n-1) + a(n-4) - 2*a(n-5) for n>7." and
"G.f.: (1 +x -3*x^2 -3*x^3 -4*x^4 +12*x^5 +16*x^6 -64*x^7 +64*x^10) /
((1 -x)*(1 +x)*(1 -2*x)*(1 +x^2))."

Formalization notes. Stage zero has one ON cell at the origin. The rule updates the whole
integer plane using bit c + 2s of 62, with s the number of ON cells among the four orthogonal
neighbours and c the centre. The cells (0, 0), ..., (n, 0) of stage n are read as binary digits
with the origin most significant. The sequence starts at index 0. The generating function is
cross-multiplied in ℤ⟦X⟧.

What changed. The former edition took the recurrence for all n > 7, as printed. That fails at
n = 10 (a(10) = 371, while 2*a(9) + a(6) - 2*a(5) = 307), and it contradicts the printed
generating function, whose numerator has degree 10. Here the recurrence is asked for n > 10,
the range that the generating function gives. The generating function is unchanged.
-/

namespace OMA.S_oeis_a278667_c2

open PowerSeries

def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | n + 1, x, y => Nat.testBit 62 ((state n x y).toNat + 2 *
      ((state n (x - 1) y).toNat + (state n (x + 1) y).toNat +
       (state n x (y - 1)).toNat + (state n x (y + 1)).toNat))

def a (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), ((state n (j : ℤ) 0).toNat : ℤ) * 2 ^ (n - j)

theorem main :
    (∀ n : ℕ, 10 < n → a n = 2 * a (n - 1) + a (n - 4) - 2 * a (n - 5)) ∧
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + X ^ 2)) =
      (1 + X - 3 * X ^ 2 - 3 * X ^ 3 - 4 * X ^ 4 + 12 * X ^ 5 + 16 * X ^ 6 - 64 * X ^ 7
       + 64 * X ^ 10 : PowerSeries ℤ)) := by
  sorry

end OMA.S_oeis_a278667_c2
