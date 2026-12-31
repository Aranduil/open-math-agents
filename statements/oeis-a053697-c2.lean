-- corrects: oeis-a053697
import Mathlib

/-!
# OEIS A053697: Base-11 digit-inverse addition sequence (corrected edition)

Source: https://oeis.org/A053697 (Conjectures from Colin Barker, Feb 15 2016; formulas from Robert Israel, Feb 15 2016).
Credit: @yhay81

Correction of `oeis-a053697`: Colin Barker prints the recurrence
`a(n) = a(n - 2) + 10 * a(n - 3) - 10 * a(n - 5)` "for n > 7" alongside the generating function
`x * (1 + 2*x + 7*x^2 + 2*x^3 - x^4 + 10*x^5 - 10*x^6 + 10*x^8) / ((1 - x) * (1 + x) * (1 - 10*x^3))`.
Because the numerator has degree `9` (`10*x^9`), the recurrence holds for `n > 9` (it fails at
`n = 9`, where `a(9) = 947` while `a(7) + 10*a(6) - 10*a(4) = 137 + 940 - 140 = 937`).
This corrected edition changes `7 < n` to `9 < n` in the recurrence conjunct.
-/

namespace OMA.S_oeis_a053697_c2

open PowerSeries

/-- Replace each nonzero base-11 digit by its inverse modulo 11 and delete the zero digits. -/
def inv (x : ℕ) : ℕ :=
  Nat.ofDigits 11 (((Nat.digits 11 x).filter fun d => d ≠ 0).map fun d => d ^ 9 % 11)

/-- The terms as numbers: v 1 = 1 and v (n + 1) = v n + inv (v n). -/
def v : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => v (n + 1) + inv (v (n + 1))

/-- A053697(n): v(n) displayed with its base-11 digits. -/
def a (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 11 (v n))

/-- Barker's conjectures with the recurrence range corrected from `n > 7` to `n > 9`. -/
theorem main :
    (∀ n : ℕ, 9 < n → (a n : ℤ) = a (n - 2) + 10 * a (n - 3) - 10 * a (n - 5)) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X ^ 3)) =
      (X * (1 + 2 * X + 7 * X ^ 2 + 2 * X ^ 3 - X ^ 4 + 10 * X ^ 5 - 10 * X ^ 6 + 10 * X ^ 8) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a053697_c2
