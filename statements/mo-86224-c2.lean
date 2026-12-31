-- corrects: mo-86224
import Mathlib

/-!
# Integer points in dilations of a disk of volume one are not eventually polynomial

Source: https://mathoverflow.net/questions/86224
Credit: @yhay81 (correcting `mo-86224`, originally submitted by @Genbox).

For a positive integer `n`, let `i(D, n)` be the number of integer points `(x, y)` in the disk
`x^2 + y^2 ≤ n^2 / π` (area one, dilated by `n`), equivalently `π (x^2 + y^2) ≤ n^2`. Question
(1) asks whether `i(D, n)` is a polynomial for `n` sufficiently large.

What changed: the original edition `mo-86224` only checked `i(D, n) = n^2` for `1 ≤ n ≤ 40`
(an incidental observation in the question) and omitted questions (1) to (4). This corrected
edition states the negative answer to question (1), reusing `pts` unchanged from `mo-86224`.

Conventions: `pts n` counts `(a - n, b - n)` for `0 ≤ a, b ≤ 2n` satisfying `π (x^2 + y^2) ≤ n^2`,
which captures all lattice points in the disk because `π ≥ 1` implies `|x|, |y| ≤ n`.

Not covered: questions (2) rationality, (3) algebraicity, and (4) D-finiteness of the generating
function `∑_{n ≥ 0} i(D, n) x^n`, the table up to `n = 500`, and whether `i(D, n) = n^2` for
infinitely many `n`.
-/

namespace OMA.S_mo_86224_c2

open Classical in
/-- Number of integer points `(a - n, b - n)`, `0 <= a, b <= 2n`, with `pi * (x^2 + y^2) <= n^2`. -/
noncomputable def pts (n : ℕ) : ℕ :=
  ((Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter
    (fun p : ℕ × ℕ => Real.pi * (((p.1 : ℤ) - n) ^ 2 + ((p.2 : ℤ) - n) ^ 2 : ℤ) ≤ (n : ℝ) ^ 2)).card

/-- Question (1): `i(D, n)` is not given by a polynomial for all sufficiently large `n`. -/
theorem main :
    ¬ ∃ (P : Polynomial ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n → (pts n : ℝ) = P.eval (n : ℝ) := by
  sorry

end OMA.S_mo_86224_c2
