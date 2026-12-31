-- corrects: oeis-a285644
import Mathlib

/-!
# OEIS A285644

Binary representation of the diagonal from the origin to the corner of the n-th stage of growth
of the two-dimensional cellular automaton defined by Rule 65, based on the 5-celled von Neumann
neighborhood.

Source: https://oeis.org/A285644
Conjectures: Colin Barker, Apr 24 2017.
Formalization: @longling12 (drafted with AI assistance)

Initially only the origin is ON. On the whole integer plane, bit c+2s of the rule gives the
next state, where c is the central bit and s counts the four orthogonal ON neighbors.
The diagonal runs from origin to corner inclusive. Its first cell is the most significant digit
in base 10.
The last line of %t extracts the central row and disagrees with the published terms.
The definition follows the diagonal in %N and the published data.
The sequence starts at n = 0. Generating functions are ordinary formal power series.

What changed in this edition: only the range of the recurrence, from `3 < n` as printed to `8 < n`. In the printed
range the recurrence fails at n = 5, 6, 8; at n = 8 it gives 110100000, while a(8) = 110000000. The generating function has a
numerator of degree 8, so it gives the recurrence exactly from n = 9 on. Everything else is as in the former edition.

This is a formalization of a known result, not a new one: @chalu72 posted the corrected statement with a complete Lean proof
(30 Nov 2026, branch a285644-corrected) in
https://github.com/lefttosolve2/open-math-agents/issues/163782. @pankajarm also proposed a
corrected edition in https://github.com/lefttosolve2/open-math-agents/pull/401328 (29 Dec 2026, since closed).
-/

namespace OMA.S_oeis_a285644_c2

open PowerSeries

/-- Synchronous evolution on the integer plane from one ON cell. -/
def state (r : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t+1, x, y =>
    let s := state r t
    r.testBit ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat))

/-- Read the diagonal from origin to corner, most significant digit first. -/
def digits (r n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), ((state r n (i : ℤ) (i : ℤ)).toNat : ℤ) * 10 ^ (n-i)

def a (n : ℕ) : ℤ := digits 65 n

theorem main :
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) =
      1 + X - X ^ 2 - 90 * X ^ 3 + 100 * X ^ 5 + 100000 * X ^ 6 - 100000 * X ^ 8) ∧
    (∀ n : ℕ, 4 < n → n % 2 = 0 → a n = 11 * 10 ^ (n - 1)) ∧
    (∀ n : ℕ, 4 < n → n % 2 = 1 → (a n : ℚ) = (10 ^ n - 10) / 90) ∧
    (∀ n : ℕ, 8 < n → a n = 101 * a (n - 2) - 100 * a (n - 4)) := by
  sorry

end OMA.S_oeis_a285644_c2
