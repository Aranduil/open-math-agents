-- corrects: oeis-a190036
import Mathlib

/-!
# A190036, nondecreasing sums of recent entries (corrected edition)

Source: https://oeis.org/A190036 (Conjectures from Colin Barker, May 04 2018).
Credit: @yhay81

Correction of `oeis-a190036` (originally submitted by @KoaOkano): the parent statement encoded
Colin Barker's printed recurrence `a(n) = 3 * a(n - 1) - 3 * a(n - 2) + a(n - 3)` with range
`n > 4` (`sequence (k + 5)`), which fails at `n = 6` (`k = 1`: `a(6) = 53` while
`3 * a(5) - 3 * a(4) + a(3) = 3 * 39 - 3 * 27 + 18 = 54`). Because the paired generating function
`x * (7 - 9*x + 3*x^2 + 2*x^3 - x^5) / (1 - x)^3` has numerator degree `6` (`-x^6`), the
recurrence follows from the generating function starting at `n > 6` (`sequence (k + 7)`).
This corrected edition changes `sequence (k + 5)` to `sequence (k + 7)` in the recurrence conjunct.

Generate the arrangements one entry at a time. The reversed prefix stores the latest values first.
Each new value lies in `0..4` and is at least the last, and from the third entry onward it is
one of the sums allowed by the original rule. Index zero has coefficient zero because the OEIS
sequence starts at one.
-/

namespace OMA.S_oeis_a190036_c2

def fits (x : ℕ) : List ℕ → Bool
  | [] | [_] => true
  | [a, b] => decide (x = a ∨ x = b ∨ x = a + b)
  | a :: b :: c :: _ => decide (x = a ∨ x = b ∨ x = c ∨ x = a + b ∨ x = a + c ∨ x = b + c)

def extend : ℕ → List ℕ → ℤ
  | 0, row => if row.head? = some 4 then 1 else 0
  | m + 1, row => (Finset.range 5).sum fun x =>
    if row.headD 0 ≤ x ∧ fits x row = true then extend m (x :: row) else 0

def sequence (n : ℕ) : ℤ := if n = 0 then 0 else extend (n + 2) []

def lag (d n : ℕ) : ℤ := if d ≤ n then sequence (n - d) else 0
def numerator (n : ℕ) : ℤ := if n = 1 then 7 else if n = 2 then -9 else if n = 3 then 3 else if n = 4 then 2 else if n = 6 then -1 else 0

theorem main :
    (∀ n : ℕ, lag 0 n - 3 * lag 1 n + 3 * lag 2 n - lag 3 n = numerator n) ∧
    (∀ k : ℕ, sequence (k + 7) = 3 * sequence (k + 6) - 3 * sequence (k + 5) + sequence (k + 4)) := by
  sorry

end OMA.S_oeis_a190036_c2
