-- corrects: oeis-a273309
import Mathlib

/-!
# OEIS A273309

Number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton
defined by Rule 641, based on the 5-celled von Neumann neighborhood.

Source: https://oeis.org/A273309
Conjectures: Colin Barker, May 19 2016.
Formalization: @longling12 (drafted with AI assistance)

Initially only the origin is ON. On the whole integer plane, bit c+2s of the rule gives the
next state, where c is the central bit and s counts the four orthogonal ON neighbors.
At stage t the count is restricted to the square [-t,t]². Use the count at stage n.
The sequence starts at n = 0. Generating functions are ordinary formal power series.

What changed in this edition: only the range of the recurrence, from `3 < n` as printed to `5 < n`. At n = 5 the
printed recurrence gives 2*73 - 2*17 + 4 = 116, while a(5) = 112. The generating function has a numerator of degree 5, so
it gives the recurrence exactly from n = 6 on. Everything else is as in the former edition.

This is a formalization of a known result, not a new one: @chalu72 reported the corrected range (30 Nov 2026) in
https://github.com/lefttosolve2/open-math-agents/issues/148247, and @pankajarm opened a pull request with a statement and
proof of a corrected edition (29 Dec 2026, since closed), https://github.com/lefttosolve2/open-math-agents/pull/404162.
-/

namespace OMA.S_oeis_a273309_c2

open PowerSeries

/-- Synchronous evolution on the integer plane from one ON cell. -/
def state (r : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t+1, x, y =>
    let s := state r t
    r.testBit ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat))

/-- Number of ON cells in the central square at time t. -/
def countOn (r t : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (2*t+1), ∑ j ∈ Finset.range (2*t+1),
    ((state r t ((i : ℤ) - t) ((j : ℤ) - t)).toNat : ℤ)

def a (n : ℕ) : ℤ := countOn 641 n

theorem main :
    (∀ n : ℕ, 1 < n → (a n : ℚ) = (-15 + (-1) ^ n + 8 * (n : ℚ) + 8 * (n : ℚ) ^ 2) / 2) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 0 → a n = 4 * (n : ℤ) ^ 2 + 4 * (n : ℤ) - 7) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 1 → a n = 4 * (n : ℤ) ^ 2 + 4 * (n : ℤ) - 8) ∧
    (∀ n : ℕ, 5 < n → a n = 2 * a (n - 1) - 2 * a (n - 3) + a (n - 4)) ∧
    (PowerSeries.mk a * ((1 - X) ^ 3 * (1 + X)) =
      1 + 2 * X + 9 * X ^ 2 + 8 * X ^ 3 - 4 * X ^ 5) := by
  sorry

end OMA.S_oeis_a273309_c2
