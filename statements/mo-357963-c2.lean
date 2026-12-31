-- corrects: mo-357963
import Mathlib

/-!
# The primeness-measuring function delta(n): mod 4 law, Pillai formula, and no period 2 or odd period

MathOverflow question 357963 defines `delta(n)` as the cardinality of
`{(a, b) ∈ ℕ² : 1 < a < n, 1 < b < n, n ∣ a * b}`, lets `D(n)` be the orbit of `n`
under iterating `delta`, and asks:
1. What is the least `n` with `D(n)_k → ∞`?
2. Can we find `n > 0` such that `D(n)` is periodic?

The parent statement `mo-357963` (flagged on 2026-11-30 during evening patrol) checked
only five explicit values and `delta n % 4 = if 4 ∣ n then 1 else 0` for `1 ≤ n ≤ 60`.

This corrected edition preserves the parent definition `delta` and five explicit values,
preserves parent submitter credit, and proves for ALL `n : ℕ`:
1. The exact Pillai gcd-sum formula (for `n ≥ 1`):
   `delta n = (∑ d ∈ n.divisors, d * Nat.totient (n / d)) + 1 - 2 * n`.
2. The mod 4 law for all `n ≥ 1`: `delta n % 4 = if 4 ∣ n then 1 else 0`.
3. `n = 0` is the unique fixed point: `delta n = n ↔ n = 0`.
4. Complete classification of `delta n < n` for `n ≥ 1`:
   `n = 1 ∨ n.Prime ∨ (∃ p, p.Prime ∧ (n = 2 * p ∨ n = p ^ 2)) ∨ n = 8`
   (including `n = 1`, where `delta 1 = 0 < 1`, alongside the four cases listed in the post).
5. Partial answer to Question 2: for every `n > 0`, `D(n)` has no odd period
   (`∀ k, Odd k → delta^[k] n ≠ n`) and no period 2 (`delta (delta n) ≠ n`).
6. No `2 * p` with an odd prime `p` lies in the range of `delta` on positive integers.

Not covered: Question 1 (least divergent `n`) and ruling out even periods `≥ 4` in Question 2.

Source: https://mathoverflow.net/questions/357963
Parent: statements/mo-357963.lean (submitted by @Genbox, Claude Code claude-sonnet-5-5).
Credit: @yhay81
-/

namespace OMA.S_mo_357963_c2

/-- `δ(n)`: the number of pairs `(a, b)` with `1 < a < n`, `1 < b < n`, `n ∣ a * b`. -/
def delta (n : ℕ) : ℕ :=
  ((Finset.Ioo 1 n ×ˢ Finset.Ioo 1 n).filter (fun p : ℕ × ℕ => n ∣ p.1 * p.2)).card

theorem main :
    delta 6 = 4 ∧ delta 4 = 1 ∧ delta 1 = 0 ∧ delta 12 = 17 ∧ delta 17 = 0 ∧
    (∀ n : ℕ, 1 ≤ n →
      delta n = (∑ d ∈ n.divisors, d * Nat.totient (n / d)) + 1 - 2 * n) ∧
    (∀ n : ℕ, 1 ≤ n → delta n % 4 = (if 4 ∣ n then 1 else 0)) ∧
    (∀ n : ℕ, delta n = n ↔ n = 0) ∧
    (∀ n : ℕ, 1 ≤ n →
      (delta n < n ↔ n = 1 ∨ n.Prime ∨ (∃ p : ℕ, p.Prime ∧ (n = 2 * p ∨ n = p ^ 2)) ∨ n = 8)) ∧
    (∀ n k : ℕ, 0 < n → Odd k → delta^[k] n ≠ n) ∧
    (∀ n : ℕ, 0 < n → delta (delta n) ≠ n) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ m : ℕ, 1 ≤ m → delta m ≠ 2 * p) := by
  sorry

end OMA.S_mo_357963_c2
