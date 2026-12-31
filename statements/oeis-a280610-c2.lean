-- corrects: oeis-a280610
import Mathlib

/-!
# OEIS A280610: Rule 294 right x-axis (corrected edition)

Source: https://oeis.org/A280610 (Conjectures from Colin Barker, Jan 7, 2017; empirical g.f.
from Ilya Gutkovskiy, Jan 6, 2017).
Credit: @yhay81

Correction of `oeis-a280610`: Colin Barker prints the recurrence
`a(n) = 2 * a(n - 1) + a(n - 2) - 2 * a(n - 3)` "for n > 4", which fails only at `n = 6`
(`a(6) = 65` vs `2 * a(5) + a(4) - 2 * a(3) = 78 + 17 - 14 = 81`) and holds for all `n > 6`,
matching Ilya Gutkovskiy's empirical g.f. whose numerator has degree `6`. This corrected edition
changes `4 < n` to `6 < n` in the recurrence conjunct.
-/

namespace OMA.S_oeis_a280610_c2

/-- One step of the two-dimensional outer totalistic Rule 294 on the von Neumann neighborhood. -/
def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 294 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))

/-- Stage n of Rule 294 started from a single ON cell at the origin. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)

/-- A280610(n): the cells (0, 0)..(n, 0) of stage n read in binary from origin to right edge. -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n (i : ℤ) 0).toNat * 2 ^ (n - i)

/-- Barker's closed-form and recurrence conjectures for A280610. -/
theorem main :
    (∀ n : ℕ, 3 < n → (a n : ℤ) = 4 - 3 * (-1 : ℤ) ^ n + 2 ^ n) ∧
    (∀ n : ℕ, 6 < n → (a n : ℤ) = 2 * a (n - 1) + a (n - 2) - 2 * a (n - 3)) := by
  sorry

end OMA.S_oeis_a280610_c2
