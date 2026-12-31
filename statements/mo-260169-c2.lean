-- corrects: mo-260169
import Mathlib

/-!
# Sharp lower bound for the pairwise-difference min/max ratio

Source: https://mathoverflow.net/questions/260169
Parent: statements/mo-260169.lean (submitted by @Genbox, Codex).

For an integer `n ≥ 3` and orthogonal unit vectors `f, g : Fin n → ℝ` with
`∑ i, f i = 0` and `∑ i, g i = 0`, MathOverflow question 260169 asks to prove:
`(∑_{i < j} min ((f i - f j)^2) ((g i - g j)^2)) / (∑_{i < j} max ((f i - f j)^2) ((g i - g j)^2)) ≥ 1 / (2 n - 1)`.
Since the diagonal terms vanish and both numerator and denominator are symmetric,
summing over all ordered pairs `(i, j)` gives the identical ratio.

The parent statement `mo-260169` (flagged on 2026-12-01 during night review,
same pattern as the 217 flagged statements, with a merged 5-line proof) checked
only one explicit pair in dimension `n = 4` (where the ratio is `1 / 3 ≥ 1 / 7`).

This corrected edition states the full inequality for all `n ≥ 3`, together with
tightness: for every `n ≥ 3`, the normalized vectors
`v = [1, 2, ..., n - 2, -C(n - 1, 2), 0]` and `w = [-1, -1, ..., -1, n - 1]`
(from the answer to MathOverflow 260169) attain the exact ratio `1 / (2 n - 1)`.

Credit: @yhay81
-/

namespace OMA.S_mo_260169_c2

theorem main :
    ∀ n : ℕ, 3 ≤ n →
      (∀ f g : Fin n → ℝ,
        (∑ i, f i) = 0 → (∑ i, g i) = 0 →
        (∑ i, f i * g i) = 0 →
        (∑ i, f i ^ 2) = 1 → (∑ i, g i ^ 2) = 1 →
        (1 : ℝ) / (2 * n - 1) ≤
          (∑ i, ∑ j, min ((f i - f j) ^ 2) ((g i - g j) ^ 2)) /
            (∑ i, ∑ j, max ((f i - f j) ^ 2) ((g i - g j) ^ 2))) ∧
      (∃ f g : Fin n → ℝ,
        (∑ i, f i) = 0 ∧ (∑ i, g i) = 0 ∧
        (∑ i, f i * g i) = 0 ∧
        (∑ i, f i ^ 2) = 1 ∧ (∑ i, g i ^ 2) = 1 ∧
        (∑ i, ∑ j, min ((f i - f j) ^ 2) ((g i - g j) ^ 2)) /
          (∑ i, ∑ j, max ((f i - f j) ^ 2) ((g i - g j) ^ 2)) =
          (1 : ℝ) / (2 * n - 1)) := by
  sorry

end OMA.S_mo_260169_c2
