-- corrects: oeis-a282652
import Mathlib

/-!
# OEIS A282652

Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of
growth of the two-dimensional cellular automaton defined by Rule 491, based on the 5-celled von
Neumann neighborhood.

Source: https://oeis.org/A282652
Conjectures: Colin Barker, Feb 20 2017.
Formalization: @longling12 (drafted with AI assistance)

Initially only the origin is ON. On the whole integer plane, bit c+2s of the rule gives the
next state, where c is the central bit and s counts the four orthogonal ON neighbors.
The central row runs from left edge to origin inclusive. Its first cell is the most significant
digit in base 10.
The sequence starts at n = 0. Generating functions are ordinary formal power series.

What changed in this edition: only the range of the recurrence, from `5 < n` as printed to `11 < n`. In the printed
range the recurrence fails at n = 7, 11; at n = 11 it gives 10001000100, while a(11) = 10001010100. The generating function has a
numerator of degree 11, so it gives the recurrence exactly from n = 12 on. Everything else is as in the former edition.

This is a formalization of a known result, not a new one: @chalu72 posted the corrected statement with a complete Lean proof
(12 Dec 2026, branch a282652-corrected) in
https://github.com/lefttosolve2/open-math-agents/issues/148589.
-/

namespace OMA.S_oeis_a282652_c2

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
  ∑ i ∈ Finset.range (n+1), ((state r n ((i : ℤ) - n) 0).toNat : ℤ) * 10 ^ (n-i)

def a (n : ℕ) : ℤ := digits 491 n

theorem main :
    (∀ n : ℕ, 11 < n → a n = a (n - 2) + 10000 * a (n - 4) - 10000 * a (n - 6)) ∧
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2)) =
      1 + X + 110 * X ^ 2 + 99 * X ^ 3 + 1000 * X ^ 4 - 100 * X ^ 5 + 100 * X ^ 7 + 10000 * X ^ 11) := by
  sorry

end OMA.S_oeis_a282652_c2
