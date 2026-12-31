-- corrects: oeis-a221212
import Mathlib

/-!
# OEIS A221212: Rounded areas in the unit golden spiral (corrected edition)

Source: https://oeis.org/A221212 (Conjecture from Colin Barker, Mar 12 2013).
Credit: @yhay81

Correction of `oeis-a221212` (originally submitted by @jaredwilder): Colin Barker prints the
recurrence `a(n) = 3 * a(n - 2) - a(n - 4)` "for n > 5" alongside the generating function
`-x * (x + 1) * (x^7 - x^6 - x^5 + x^4 + x^3 + x^2 - 2*x - 1) / ((x^2 - x - 1) * (x^2 + x - 1))`.
Because the numerator has degree `9` (`-x^9`), the recurrence holds for `n > 9` (it fails at
`n = 7` with `25 ≠ 3 * 9 - 4 = 23` and at `n = 9` with `65 ≠ 3 * 25 - 9 = 66`).
This corrected edition changes `5 < n` to `9 < n` in the recurrence conjunct.
-/

namespace OMA.S_oeis_a221212_c2

open PowerSeries

/-- The values x(n) of the entry's program (x 0 = 0 is a placeholder for the term the entry
does not have). -/
noncomputable def x : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => Real.goldenRatio + 1
  | 3 => Real.goldenRatio + 2
  | n + 4 =>
    if (n + 4) % 2 = 0 then (Nat.fib (n + 4) : ℝ) * Real.goldenRatio + Nat.fib (n + 3)
    else x (n + 3) + x (n + 1)

/-- A221212(n) = round(x(n)). -/
noncomputable def a (n : ℕ) : ℤ := round (x n)

/-- Barker's conjectures with the recurrence range corrected from `n > 5` to `n > 9`. -/
theorem main :
    (∀ n : ℕ, 9 < n → (a n : ℤ) = 3 * a (n - 2) - a (n - 4)) ∧
    mk (fun n => (a n : ℤ)) * ((X ^ 2 - X - 1) * (X ^ 2 + X - 1)) =
      (- X * (X + 1) * (X ^ 7 - X ^ 6 - X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 - 2 * X - 1) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a221212_c2
