-- corrects: mo-496006
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# A determinant interpolation of the Jacobi symbol

Source: Eddy Ardonne, https://mathoverflow.net/questions/496006
Credit: @yhay81 (correcting `mo-496006`, originally submitted by @ijohanne).

For an odd integer `n >= 3` and real `r`, define the symmetric matrices `A_{(n+1)/2}(r)` and
`B_{(n-1)/2}(r)` and set `g(n, r) = det A(r) * det B(r)`. The source asks how to prove that
`g(n, k) = (k / n)` (the Jacobi symbol) for integers `k`, that `|g(n, r)| <= 1` for all real `r`,
and that `g(n, r) = ±1` if and only if `r` is an integer with `(r / n) = ±1`.

What changed relative to `mo-496006`:
- The off-diagonal entries of row and column zero of `cosineMatrix` are changed from
  `2 / Real.sqrt n` to `Real.sqrt 2 / Real.sqrt n`, fixing the transcription error flagged in open
  review (the posted `2 / √n` already fails at `n = 3, r = 1` with `g(3, 1) = 5/3`, whereas the
  source states that `A` and `B` are orthogonal for integer `r` coprime to `n`).
- The hypothesis `0 < n` is strengthened to `3 ≤ n` so that the sine matrix `B_{(n-1)/2}(r)`
  (indexed by `1, ..., (n-1)/2` in the source) is nonempty. At `n = 1`, `B` is `0 × 0` and
  `g(1, r) = 1` identically for all real `r`, violating `g(n, r) = ±1 ↔ (r / n) = ±1` at
  non-integer `r`.

Conventions:
- `cosineMatrix n r` has `Fin ((n + 1) / 2)` indices starting at `0`.
- `sineMatrix n r` has `Fin ((n - 1) / 2)` indices shifted by `+1` from the source's `1, ..., (n-1)/2`.
- The Jacobi symbol is Mathlib's `jacobiSym k n`.

Not covered: the background remark relating `A` and `B` to `F`-matrices of metaplectic modular
tensor categories, and Eisenstein's product formula `f(r, n)` mentioned as context.
-/

namespace OMA.S_mo_496006_c2

/-- The cosine matrix has indices starting at zero, with off-diagonal row/column-zero entries
normalized to `√2 / √n`. -/
noncomputable def cosineMatrix (n : ℕ) (r : ℝ) :
    Matrix (Fin ((n + 1) / 2)) (Fin ((n + 1) / 2)) ℝ :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then 1 / Real.sqrt n
    else if i.val = 0 ∨ j.val = 0 then Real.sqrt 2 / Real.sqrt n
    else 2 / Real.sqrt n * Real.cos (2 * i.val * j.val * r * Real.pi / n)

/-- In the sine matrix the source's indices are one more than the `Fin` indices. -/
noncomputable def sineMatrix (n : ℕ) (r : ℝ) :
    Matrix (Fin ((n - 1) / 2)) (Fin ((n - 1) / 2)) ℝ :=
  fun i j =>
    let k := i.val + 1
    let l := j.val + 1
    (-1 : ℝ) ^ (k + l + 1) * (2 / Real.sqrt n) * Real.sin (2 * k * l * r * Real.pi / n)

noncomputable def g (n : ℕ) (r : ℝ) : ℝ := (cosineMatrix n r).det * (sineMatrix n r).det

/-- Integer interpolation, the global bound, and its signed equality cases for odd `n ≥ 3`. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n → Odd n →
      (∀ k : ℤ, g n k = (jacobiSym k n : ℝ)) ∧
      (∀ r : ℝ, |g n r| ≤ 1) ∧
      (∀ (r : ℝ) (s : ℤ), s = 1 ∨ s = -1 →
        (g n r = (s : ℝ) ↔ ∃ k : ℤ, r = (k : ℝ) ∧ jacobiSym k n = s)) := by
  sorry

end OMA.S_mo_496006_c2
