-- corrects: mo-242304
import Mathlib

/-!
# No polynomial degree threshold for distinct-row, distinct-column binary matrices

Source: https://mathoverflow.net/questions/242304 (fourth question in question body).
Credit: @yhay81 (correcting `mo-242304`, originally submitted by @Genbox).

Question (MathOverflow 242304): considering polynomials in `𝔽₂[x, y]` of `x`-degree `n_x` and
`y`-degree `n_y` whose `x^i`-coefficient polynomials (in `y`) are pairwise distinct and whose
`y^j`-coefficient polynomials (in `x`) are pairwise distinct, the fourth question asks whether
there exists `c > 0` such that no such polynomial exists for sufficiently large `n_x, n_y` with
`n_y > n_x^c`. The answer is negative: since `2^(n_x + 1)` eventually dominates `n_x^c`, one can
form an `(n_x + 1) × (n_y + 1)` Boolean matrix with distinct rows, distinct columns, and nonzero
last row and last column.

What changed relative to `mo-242304`:
- The parent edition only proved the pigeonhole bounds `m ≤ 2^n ∧ n ≤ 2^m` and addressed none of
  the four questions in the post.
- This corrected edition formalizes the negative answer to the fourth question (the polynomial
  threshold `c > 0`).

Conventions:
- An `𝔽₂[x, y]` polynomial of `x`-degree `n_x` and `y`-degree `n_y` is represented by its
  coefficient array `M : Fin (n_x + 1) → Fin (n_y + 1) → Bool`, with `M i j = true` iff `x^i y^j`
  has coefficient `1`.
- Distinct `x^i`-coefficient polynomials are `Function.Injective M`, distinct `y^j`-coefficient
  polynomials are `Function.Injective (fun j i => M i j)`, `x`-degree `n_x` is
  `∃ j, M (Fin.last n_x) j = true`, and `y`-degree `n_y` is `∃ i, M i (Fin.last n_y) = true`.
- `n_x^c` is the real power `(n_x : ℝ) ^ c`.

Not covered: the first three questions in the post (exact count of permutation equivalence
classes, basis structure, and organization under `GL × GL`).
-/

namespace OMA.S_mo_242304_c2

/-- Negative answer to the fourth question of MO 242304: no `c > 0` forces nonexistence for all
sufficiently large `n_x, n_y` with `n_y > n_x^c`. -/
theorem main :
    ¬ ∃ (c : ℝ), 0 < c ∧ ∃ N : ℕ, ∀ n_x n_y : ℕ,
      N ≤ n_x → N ≤ n_y → (n_x : ℝ) ^ c < (n_y : ℝ) →
        ¬ ∃ M : Fin (n_x + 1) → Fin (n_y + 1) → Bool,
          Function.Injective M ∧
          Function.Injective (fun j i => M i j) ∧
          (∃ j, M (Fin.last n_x) j = true) ∧
          (∃ i, M i (Fin.last n_y) = true) := by
  sorry

end OMA.S_mo_242304_c2
