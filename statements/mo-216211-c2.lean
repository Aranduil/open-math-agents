-- corrects: mo-216211
import Mathlib

/-!
# Volume of a box-constrained standard simplex

Source: https://mathoverflow.net/questions/216211
Credit: @SultanovIlnur

The question asks for a way to find the volume of the feasible region of a standard simplex
satisfying range constraints `x_1 + ... + x_m = 1` and `a_i ≤ x_i ≤ b_i` for `a_i, b_i ∈ (0, 1)`
with `a_i ≤ b_i`, including when some constraints are redundant or the region has volume zero.

The former edition (`mo-216211`) formalized only an algebraic feasibility criterion for the
two-variable case `m = 2`, omitting both general dimension and volume.

Conventions: Writing `m = n + 1` with `n ≥ 1`, we eliminate the final coordinate
`x_n = 1 - ∑_{i < n} x_i` and measure the feasible region in `ℝ^n` under `n`-dimensional Lebesgue
measure (which equals `1 / √(n + 1)` times the intrinsic `n`-dimensional Hausdorff volume on the
hyperplane `∑ x_i = 1`, giving `1 / n!` for the unconstrained standard simplex). The exact
inclusion-exclusion formula equals `1 / n! * ∑_{I ⊆ Fin (n + 1)} (-1)^|I| * max(0, 1 - ∑ a_i - ∑_{i ∈ I} (b_i - a_i))^n`,
which is nonnegative and vanishes whenever the region is empty or degenerate.
-/

namespace OMA.S_mo_216211_c2

open MeasureTheory

/-- The feasible region of the box-constrained simplex in `n + 1` variables, parameterized by its
first `n` coordinates (the last coordinate being `1 - ∑ i, x i`). -/
def feasibleSimplex {n : ℕ} (a b : Fin (n + 1) → ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i : Fin n, a i.castSucc ≤ x i ∧ x i ≤ b i.castSucc) ∧
       a (Fin.last n) ≤ 1 - ∑ i, x i ∧ 1 - ∑ i, x i ≤ b (Fin.last n)}

/-- The closed-form inclusion-exclusion volume formula for `feasibleSimplex a b`. -/
noncomputable def simplexBoxVolume {n : ℕ} (a b : Fin (n + 1) → ℝ) : ℝ :=
  (1 / (n.factorial : ℝ)) *
    ∑ I : Finset (Fin (n + 1)),
      (-1 : ℝ) ^ I.card * (max 0 (1 - ∑ i, a i - ∑ i ∈ I, (b i - a i))) ^ n

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ (a b : Fin (n + 1) → ℝ),
    (∀ i, 0 < a i ∧ a i ≤ b i ∧ b i < 1) →
    0 ≤ simplexBoxVolume a b ∧
    volume (feasibleSimplex a b) = ENNReal.ofReal (simplexBoxVolume a b) := by
  sorry

end OMA.S_mo_216211_c2
