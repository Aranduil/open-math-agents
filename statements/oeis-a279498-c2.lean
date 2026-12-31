-- corrects: oeis-a279498
import Mathlib

/-!
# A279498: Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by Rule 161, based on the 5-celled von Neumann neighborhood.

Source: https://oeis.org/A279498 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Dec 14 2016.
Formalization: @longling12 (drafted with AI assistance)

Stage zero has one ON cell at the origin. The rule updates the whole integer plane
using bit c + 2s, with s the sum of the four orthogonal neighbors and c the center.
The x-axis is read in base 10 with the outer endpoint most significant.
The sequence starts at index 0. The ordinary generating function is cross-multiplied in ℤ⟦X⟧.

What changed in this edition: only the range of the recurrence, from `6 < n` as printed to `10 < n`. In the printed
range the recurrence fails at n = 10; at n = 10 it gives 10111011101, while a(10) = 10111010101. The generating function has a
numerator of degree 10, so it gives the recurrence exactly from n = 11 on. Everything else is as in the former edition.

This is a formalization of a known result, not a new one: @chalu72 posted the corrected statement with a complete Lean proof
(1 Dec 2026, branch a279498-corrected) in
https://github.com/lefttosolve2/open-math-agents/issues/148331.
-/

namespace OMA.S_oeis_a279498_c2

open PowerSeries

def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | n + 1, x, y => Nat.testBit 161 ((state n x y).toNat + 2 *
      ((state n (x - 1) y).toNat + (state n (x + 1) y).toNat +
       (state n x (y - 1)).toNat + (state n x (y + 1)).toNat))

def a (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), ((state n ((j : ℤ) - n) 0).toNat : ℤ) * 10 ^ (n - j)

theorem main :
    (∀ n : ℕ, 10 < n → a n = a (n - 2) + 10000 * a (n - 4) - 10000 * a (n - 6)) ∧
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2)) =
      (1 + 100 * X ^ 2 + 10 * X ^ 4 + 990 * X ^ 6 - 1000 * X ^ 10 : PowerSeries ℤ)) := by
  sorry

end OMA.S_oeis_a279498_c2
