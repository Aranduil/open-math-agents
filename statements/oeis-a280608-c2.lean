-- corrects: oeis-a280608
import Mathlib

/-!
# OEIS A280608: Rule 294 left x-axis (corrected edition)

Source: https://oeis.org/A280608 (Conjectures from Colin Barker, Jan 7, 2017; empirical g.f.
from Ilya Gutkovskiy, Jan 6, 2017).
Credit: @yhay81

Correction of `oeis-a280608`: Colin Barker prints the recurrence
`a(n) = a(n - 1) + 4 * a(n - 2) - 4 * a(n - 3)` "for n > 4", which fails only at `n = 6`
(`a(6) = 65` vs `a(5) + 4 * a(4) - 4 * a(3) = 57 + 68 - 56 = 69`) and holds for all `n > 6`,
matching Ilya Gutkovskiy's empirical g.f. whose numerator has degree `6`. This corrected edition
changes `4 < n` to `6 < n` in the recurrence conjunct.
-/

namespace OMA.S_oeis_a280608_c2

/-- One step of the two-dimensional outer totalistic Rule 294 on the von Neumann neighborhood. -/
def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 294 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))

/-- Stage n of Rule 294 started from a single ON cell at the origin. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)

/-- A280608(n): the cells (-n, 0)..(0, 0) of stage n read in binary from left edge to origin. -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n ((i : ℤ) - n) 0).toNat * 2 ^ (n - i)

/-- Barker's closed-form and recurrence conjectures for A280608. -/
theorem main :
    (∀ n : ℕ, 3 < n → (a n : ℤ) = (8 - 3 * (-2 : ℤ) ^ n + 11 * 2 ^ n) / 8) ∧
    (∀ n : ℕ, 6 < n → (a n : ℤ) = a (n - 1) + 4 * a (n - 2) - 4 * a (n - 3)) := by
  sorry

end OMA.S_oeis_a280608_c2
