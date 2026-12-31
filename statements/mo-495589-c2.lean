-- corrects: mo-495589
import Mathlib

/-!
# Conjectures on weighted Gobel sequences (k >= 1, l >= 2)

Source: https://mathoverflow.net/questions/495589 (Conjectures 1 and 2 in the question body).
Credit: @yhay81

For positive integer weight `k >= 1` and initial value `l >= 2`, the weighted Gobel sequence
satisfies `w_{k,l}(1) = l` and `(n + 1) w_{k,l}(n + 1) = n w_{k,l}(n) (w_{k,l}(n)^{k-1} + 1)`,
and `M_{k,l}` is the smallest positive index `n` such that `w_{k,l}(n)` is not an integer.

What changed relative to `mo-495589`:
- Adds `1 ≤ k` and `2 ≤ l` to the first conjunct, excluding the degenerate weight `k = 0`
  (where `l + l^0` can be odd and `M_{0,4} = 2`) and the constant sequence `l = 1`
  (where `w_{k,1}(n) = 1` for all `n`), both flagged in open review.
- Also requires `1 ≤ k` and `2 ≤ l` in the second conjunct (unbounded `M_{k,l}`).
- Preserves the exact definitions `weighted` and `firstFailure` and the exact congruences
  for `M_{k,l} = 3` and `M_{k,l} = 5`.

Conventions:
- `weighted k l j` is the term at source index `j + 1`, defined over `ℚ`.
- `firstFailure k l n` means `0 < n`, `weighted k l (n - 1)` is not an integer (`den ≠ 1`),
  and all earlier terms (`1 ≤ j < n`) are integers (`den = 1`).

Not covered: the higher congruences `M_{k,l} = 7, 9, ...` in Conjecture 1.
-/

namespace OMA.S_mo_495589_c2

/-- The term at source index n + 1, using the defining sum recurrence. -/
def weighted (k l : ℕ) : ℕ → ℚ
  | 0 => l
  | n + 1 => (n + 1 : ℚ) * (weighted k l n + (weighted k l n) ^ k) / (n + 2 : ℚ)

/-- The first nonintegral term has the positive source index n. -/
def firstFailure (k l n : ℕ) : Prop :=
  0 < n ∧ (weighted k l (n - 1)).den ≠ 1 ∧
    ∀ j : ℕ, 0 < j → j < n → (weighted k l (j - 1)).den = 1

theorem main :
    (∀ k l : ℕ, 1 ≤ k → 2 ≤ l →
      (firstFailure k l 3 ↔
        (k % 2 = 1 ∧ (l % 3 = 1 ∨ l % 3 = 2)) ∨ (k % 2 = 0 ∧ l % 3 = 1)) ∧
      (firstFailure k l 5 ↔
        (k % 4 = 1 ∧ (l % 15 = 3 ∨ l % 15 = 6 ∨ l % 15 = 9 ∨ l % 15 = 12)) ∨
        (k % 4 = 0 ∧ (l % 15 = 3 ∨ l % 15 = 6 ∨ l % 15 = 8 ∨ l % 15 = 11)))) ∧
    (∀ B : ℕ, ∃ k l n : ℕ, 1 ≤ k ∧ 2 ≤ l ∧ B < n ∧ firstFailure k l n) := by
  sorry

end OMA.S_mo_495589_c2
