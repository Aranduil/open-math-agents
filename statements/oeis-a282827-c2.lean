-- corrects: oeis-a282827
import Mathlib

/-!
# A282827: Binary representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by Rule 521, based on the 5-celled von Neumann neighborhood.

Source: https://oeis.org/A282827 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Feb 22 2017.
Formalization: @longling12 (drafted with AI assistance)

Stage zero has one ON cell at the origin. The rule updates the whole integer plane
using bit c + 2s, with s the sum of the four orthogonal neighbors and c the center.
The x-axis is read in base 10 with the origin most significant.
The sequence starts at index 0. The ordinary generating function is cross-multiplied in ℤ⟦X⟧.

What changed in this edition: only the range of the recurrence, from `15 < n` as printed to `17 < n`. In the printed
range the recurrence fails at n = 17; at n = 17 it gives 1101011011111000, while a(17) = 1100011011111000. The generating function has a
numerator of degree 17, so it gives the recurrence exactly from n = 18 on. Everything else is as in the former edition.
-/

namespace OMA.S_oeis_a282827_c2

open PowerSeries

def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | n + 1, x, y => Nat.testBit 521 ((state n x y).toNat + 2 *
      ((state n (x - 1) y).toNat + (state n (x + 1) y).toNat +
       (state n x (y - 1)).toNat + (state n x (y + 1)).toNat))

def a (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), ((state n (j : ℤ) 0).toNat : ℤ) * 10 ^ (n - j)

theorem main :
    (∀ n : ℕ, 17 < n → a n = 100 * a (n - 2) + a (n - 8) - 100 * a (n - 10)) ∧
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + X ^ 2) * (1 + X ^ 4)) =
      (1 + 1100 * X ^ 4 + 111000 * X ^ 5 - 99900 * X ^ 6 - 11100000 * X ^ 7 + 101099 * X ^ 8
       + 11111000 * X ^ 9 - 10099900 * X ^ 10 - 1111100000 * X ^ 11 + 910100000 * X ^ 12
       + 110101000000 * X ^ 13 - 1100000000 * X ^ 14 + 10000000 * X ^ 15 - 1000000000000 * X ^ 17 : PowerSeries ℤ)) := by
  sorry

end OMA.S_oeis_a282827_c2
