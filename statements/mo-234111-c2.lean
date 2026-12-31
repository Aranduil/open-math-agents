-- corrects: mo-234111
import Mathlib

/-!
# Eliminating a variable from a two-variable linear recurrence

Source: https://mathoverflow.net/questions/234111
Credit: @yhay81 (correcting `mo-234111`, originally formalized by @zarnab222-dev).

The source defines the integer table `a(n, k)` by
`a(n, k) = 2 a(n, k-1) + (k+1) a(n-1, k+1) - k a(n-1, k) - a(n, k-2) + a(n-1, k-1)`
with `a(0, 0) = 1`, `a(0, k) = 0` for `k ≥ 1`, `a(n, 0) = a(n-1, 1)`, and `a(n, -1) = 0`,
and asserts that `a(n, 0)` satisfies the recurrence
`a(m+2, 0) = (2(m+1) + 1) a(m+1, 0) + a(m, 0)` with `a(0, 0) = 1` and `a(1, 0) = 0`.

What changed relative to `mo-234111`:
- The original edition clipped the recurrence to the finite range `m < 15` and was flagged in open
  review as a finite instance.
- This corrected edition removes the `m < 15` restriction so the recurrence is stated for all
  `m : ℕ`.

Conventions:
- `row` and `a` are reused verbatim from `mo-234111`.

Not covered: the closed-form ordinary generating function `f(z, 0)` obtained by solving the PDE in
the answer.
-/

namespace OMA.S_mo_234111_c2

/-- Row n of the table, computed from row n - 1 (given as `p`) by the source recurrence. -/
def row (p : ℕ → ℤ) : ℕ → ℤ
  | 0 => p 1
  | 1 => 2 * p 1 + 2 * p 2 - p 1 + p 0
  | k + 2 => 2 * row p (k + 1) + ((k : ℤ) + 3) * p (k + 3) - ((k : ℤ) + 2) * p (k + 2)
      - row p k + p (k + 1)

/-- The table a(n,k) of the source. -/
def a : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => row (a n) k

theorem main : a 0 0 = 1 ∧ a 1 0 = 0 ∧
    ∀ m : ℕ, a (m + 2) 0 = (2 * ((m : ℤ) + 1) + 1) * a (m + 1) 0 + a m 0 := by
  sorry

end OMA.S_mo_234111_c2
