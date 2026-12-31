-- corrects: oeis-a267187
import Mathlib

/-!
# OEIS A267187: Column 4 of A267181 (corrected edition)

Source: https://oeis.org/A267187 (Conjectures from Colin Barker, Jan 29, 2016).
Credit: @yhay81

Correction of `oeis-a267187`: Colin Barker prints the recurrence
`a(n) = a(n - 1) + a(n - 4) - a(n - 5)` "for n > 5" alongside the generating function
`x * (3 - 2 * x + 3 * x^2 - 4 * x^3 + 3 * x^4 - x^7 - x^8) / ((1 - x)^2 * (1 + x) * (1 + x^2))`.
Because the numerator has degree `9` (`-x^9`), the recurrence holds for `n > 9` (it fails at
`n = 8, 9`). This corrected edition changes `5 < n` to `9 < n` in the recurrence conjunct.
-/

open PowerSeries

namespace OMA.S_oeis_a267187_c2

open PowerSeries

/-- The array A267181: steps to reach the top row (i = 0) or the main diagonal (i = j). -/
def T (i j : ℕ) : ℕ :=
  if h0 : i = 0 ∨ i = j then 0 else if h1 : j < i then T j i + 1 else T i (j - i) + 1
termination_by 2 * (i + j) + (if j < i then 1 else 0)
decreasing_by
  all_goals (split_ifs <;> omega)

/-- A267187(n) = T(n, 4). -/
def a (n : ℕ) : ℕ := T n 4

/-- Barker's recurrence and generating function. -/
theorem main :
    (∀ n : ℕ, 9 < n → (a n : ℤ) = a (n - 1) + a (n - 4) - a (n - 5)) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X) * (1 + X ^ 2)) =
      (X * (3 - 2 * X + 3 * X ^ 2 - 4 * X ^ 3 + 3 * X ^ 4 - X ^ 7 - X ^ 8) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a267187_c2
