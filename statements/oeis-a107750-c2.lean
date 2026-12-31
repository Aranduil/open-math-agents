-- corrects: oeis-a107750
import Mathlib

/-!
# A107750: smallest number greater than its predecessor with a different number of binary zeros (corrected edition)

Source: https://oeis.org/A107750 (Conjectures from Colin Barker, Jul 24 2017).
Credit: @yhay81

Correction of `oeis-a107750` (originally submitted by @jagong-cmu): the parent statement copied
Colin Barker's printed recurrence `a(n) = a(n-1) + a(n-3) - a(n-4)` with the range `n > 3`
(`3 < n`), which fails at `n = 6` (`a(6) = 7` while `a(5) + a(3) - a(2) = 5 + 3 - 2 = 6`).
Because the paired generating function `x*(1+x)*(1+x^2-x^3+x^4) / ((1-x)^2*(1+x+x^2))` has
numerator degree `6`, the recurrence follows from the generating function starting at `n > 6`
(`6 < n`). This corrected edition changes `3 < n` to `6 < n` in the recurrence conjunct while
keeping the generating function and sequence definition unchanged.

Conventions:
* `zeros m` is the number of zeros in the binary representation of `m` (A023416), with `zeros 0 = 1`.
* `a (n + 1) = sInf {m | a n < m ∧ zeros m ≠ zeros (a n)}`.
* The generating function is stated over `PowerSeries ℤ` with denominator cleared.
-/

namespace OMA.S_oeis_a107750_c2

/-- The number of zeros in the binary representation of `m` (`0` is written `0`). -/
def zeros (m : ℕ) : ℕ := if m = 0 then 1 else (Nat.digits 2 m).count 0

/-- `a(0) = 0`; `a(n)` is the smallest number greater than `a(n-1)` with more or fewer
binary zeros than `a(n-1)`. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => sInf {m | a n < m ∧ zeros m ≠ zeros (a n)}

/-- Barker's conjectures with the recurrence range corrected from `n > 3` to `n > 6`. -/
theorem main :
    (PowerSeries.mk (fun n => (a n : ℤ)) *
        ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      PowerSeries.X * (1 + PowerSeries.X) *
        (1 + PowerSeries.X ^ 2 - PowerSeries.X ^ 3 + PowerSeries.X ^ 4)) ∧
    ∀ n : ℕ, 6 < n → (a n : ℤ) = a (n - 1) + a (n - 3) - a (n - 4) := by
  sorry

end OMA.S_oeis_a107750_c2
