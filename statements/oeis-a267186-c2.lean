-- corrects: oeis-a267186
import Mathlib

/-!
# OEIS A267186: Column 3 of A267181 (corrected edition)

Source: https://oeis.org/A267186 (Conjectures from Colin Barker, Jan 30, 2016).
Credit: @yhay81

Correction of `oeis-a267186`: Colin Barker prints the recurrence
`a(n) = a(n - 1) + a(n - 3) - a(n - 4)` "for n > 4" alongside the generating function
`x * (2 + x - 3 * x^2 + 3 * x^3 - x^5 - x^6) / ((1 - x)^2 * (1 + x + x^2))`.
Because the numerator has degree `7` (`-x^7`), the recurrence holds for `n > 7` (it fails at
`n = 6, 7`, where `a(6) = 2` vs `a(5) + a(3) - a(2) = 3`). This corrected edition changes
`4 < n` to `7 < n` in the recurrence conjunct.
-/

open PowerSeries

namespace OMA.S_oeis_a267186_c2

open PowerSeries

/-- The array A267181: steps to reach the top row (i = 0) or the main diagonal (i = j). -/
def T (i j : ℕ) : ℕ :=
  if h0 : i = 0 ∨ i = j then 0 else if h1 : j < i then T j i + 1 else T i (j - i) + 1
termination_by 2 * (i + j) + (if j < i then 1 else 0)
decreasing_by
  all_goals (split_ifs <;> omega)

/-- A267186(n) = T(n, 3). -/
def a (n : ℕ) : ℕ := T n 3

/-- Barker's recurrence and generating function. -/
theorem main :
    (∀ n : ℕ, 7 < n → (a n : ℤ) = a (n - 1) + a (n - 3) - a (n - 4)) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X + X ^ 2)) =
      (X * (2 + X - 3 * X ^ 2 + 3 * X ^ 3 - X ^ 5 - X ^ 6) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a267186_c2
