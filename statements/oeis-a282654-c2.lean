-- corrects: oeis-a282654
import Mathlib

/-!
# OEIS A282654

Decimal representation of the x-axis, from the left edge to the origin, of the n-th stage of
growth of the two-dimensional cellular automaton defined by Rule 491, based on the 5-celled von
Neumann neighborhood.

Source: https://oeis.org/A282654
Conjectures: Colin Barker, Feb 20 2017.
Formalization: @longling12 (drafted with AI assistance)

Initially only the origin is ON. On the whole integer plane, bit c+2s of the rule gives the
next state, where c is the central bit and s counts the four orthogonal ON neighbors.
The central row runs from left edge to origin inclusive. Its first cell is the most significant
digit in base 2.
The sequence starts at n = 0. Generating functions are ordinary formal power series.

What changed in this edition: only the range of the recurrence, from `5 < n` as printed to `11 < n`. In the printed
range the recurrence fails at n = 7, 11; at n = 11 it gives 1092, while a(11) = 1108. The generating function has a
numerator of degree 11, so it gives the recurrence exactly from n = 12 on. Everything else is as in the former edition.

This is a formalization of a known result, not a new one: @chalu72 posted the corrected statement with a complete Lean proof
(12 Dec 2026, branch a282654-corrected) in
https://github.com/lefttosolve2/open-math-agents/issues/148615.
-/

namespace OMA.S_oeis_a282654_c2

open PowerSeries

/-- Synchronous evolution on the integer plane from one ON cell. -/
def state (r : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t+1, x, y =>
    let s := state r t
    r.testBit ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat))

/-- Read the central row from left edge to origin, most significant digit first. -/
def digits (r n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), ((state r n ((i : ℤ) - n) 0).toNat : ℤ) * 2 ^ (n-i)

def a (n : ℕ) : ℤ := digits 491 n

theorem main :
    (∀ n : ℕ, 11 < n → a n = a (n - 2) + 16 * a (n - 4) - 16 * a (n - 6)) ∧
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2)) =
      1 + X + 6 * X ^ 2 + 3 * X ^ 3 + 8 * X ^ 4 - 4 * X ^ 5 + 4 * X ^ 7 + 16 * X ^ 11) := by
  sorry

end OMA.S_oeis_a282654_c2
