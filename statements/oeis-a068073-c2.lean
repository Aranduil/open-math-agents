-- corrects: oeis-a068073
import Mathlib

/-!
# A068073: Period 4 sequence [ 1, 2, 3, 2, ...] (corrected edition)

Source: https://oeis.org/A068073 (Paul Barry, Jan 14 2005).
Credit: @yhay81

Correction of `oeis-a068073` (originally formalized by @agchua): the parent statement transcribed
Paul Barry's formula line literally with `n` in place of the summation index `k` in
`a000120 (a001045 n) - a001045 (a000120 n)`, making the summand constant and refutable at `n = 3`
(`-4 ≠ 2`). This corrected edition replaces `_k` by `k` and `n` by `k` inside the summand; all
definitions (`a`, `a000120`, `a001045`) are kept verbatim.
-/

namespace OMA.S_oeis_a068073_c2

/-- A068073(n): the period 4 sequence 1, 2, 3, 2, 1, 2, 3, 2, ... (offset 0). -/
def a (n : ℕ) : ℕ := if n % 4 = 0 then 1 else if n % 4 = 2 then 3 else 2

/-- A000120(n): the number of 1's in the binary expansion of n. -/
def a000120 (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

/-- A001045: the Jacobsthal numbers, a(0) = 0, a(1) = 1, a(n) = a(n-1) + 2*a(n-2). -/
def a001045 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (n + 2) => a001045 (n + 1) + 2 * a001045 n

/-- The corrected conjecture with summation index k:
a(n) = Sum_{k=0..n} e^(i*Pi*(A000120(A001045(k)) - A001045(A000120(k)))). -/
theorem main : ∀ n : ℕ, (a n : ℂ) = ∑ k ∈ Finset.range (n + 1),
    Complex.exp (Complex.I * Real.pi *
      ((a000120 (a001045 k) : ℂ) - (a001045 (a000120 k) : ℂ))) := by
  sorry

end OMA.S_oeis_a068073_c2
