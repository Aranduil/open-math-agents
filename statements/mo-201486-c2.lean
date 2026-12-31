-- corrects: mo-201486
import Mathlib

/-!
# Lower bound `1 / m` for max-min of linear functionals on any normed space

Source: https://mathoverflow.net/questions/201486
Parent: statements/mo-201486.lean (submitted by @Genbox, Codex).

For integers `n, m >= 1`, a norm on `R^n`, and `m` linear functionals
`f_1, ..., f_m` of dual norm at least `1`, MathOverflow question 201486 asks
for lower or upper bounds on `max_{||x|| = 1} min_{1 <= i <= m} |f_i(x)|`.
The asker suggests `1 / ((n - 1) m)` in the Euclidean case and
`1 / (sqrt(n) (n - 1) m)` for a general norm (and a comment notes the formula
fails at `n = 1`).

The parent statement `mo-201486` (flagged on 2026-12-01 during night review,
same pattern as the 217 flagged statements, with a merged 7-line proof) stated
only the two-coordinate Euclidean case `n = 2, m = 2` (maximum squared minimum
`1 / 2`).

This corrected edition states:
1. The dimension-free lower bound `1 / m` for every finite-dimensional real
   normed space `V` (in particular, every norm on `R^n`, including the
   Euclidean norm and `n = 1`) and every `m >= 1` continuous linear functionals
   `f_i` with `||f_i|| >= 1` — Keith Ball's 1991 symmetric plank bound (for
   equal centered planks), which strictly improves both bounds proposed in the
   question for all `n >= 2` and also holds at `n = 1`. (Formalization follows
   the short proof by Arseniy Akopyan and Alexander Polyanskii,
   arXiv:2609.36163.)
2. Sharpness of `1 / m` for `m = n` in the `l^1` norm on `R^n` with the
   coordinate functionals.
3. The parent Euclidean `n = 2, m = 2` sharp case.

Not covered: upper bounds on the max-min (such as `sin(pi / (2 m))` for the
Euclidean plane) and the complex Hilbert-space bound `1 / sqrt(m)`.

Credit: @yhay81
-/

namespace OMA.S_mo_201486_c2

theorem main :
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        (m : ℕ), 0 < m → ∀ f : Fin m → V →L[ℝ] ℝ, (∀ i, 1 ≤ ‖f i‖) →
      ∃ x : V, ‖x‖ = 1 ∧ ∀ i, (1 : ℝ) / m ≤ |f i x|) ∧
    (∀ n : ℕ, 0 < n →
      (∀ x : Fin n → ℝ, ∑ j, |x j| = 1 → ∃ i : Fin n, |x i| ≤ (1 : ℝ) / n) ∧
      (∃ x : Fin n → ℝ, ∑ j, |x j| = 1 ∧ ∀ i : Fin n, |x i| = (1 : ℝ) / n)) ∧
    ((∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → min (x ^ 2) (y ^ 2) ≤ 1 / 2) ∧
      ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ min (x ^ 2) (y ^ 2) = 1 / 2) := by
  sorry

end OMA.S_mo_201486_c2
