-- corrects: mo-187396
import Mathlib

/-!
# Unique root, monotonicity, explicit small-n formulas, and two-sided bounds for
  `(1 - p) * ∑_{i=0}^n t^i = p * ∑_{i=0}^n (1 - t)^i`

The previous edition `mo-187396` only checked three concrete instances (`p = 1/2`,
`p = (n+1)/(n+2)`, and `n = 1`), omitting existence and uniqueness of `t(n, p)` for
general `n >= 1` and `p ∈ [1/2, (n+1)/(n+2)]`, strict monotonicity in `p`, the exact
`n = 2` radical formula, and the general lower and upper bounds asked in the question
and its answers.

Here we formalize the complete general theory for all `n ≥ 1` and `p ∈ [1/2, (n+1)/(n+2)]`:
1. Existence and uniqueness of `t ∈ [0, 1]` solving `(1 - p) ∑_{i=0}^n t^i = p ∑_{i=0}^n (1 - t)^i`,
   together with the OP's two-sided bounds `p ≤ t ≤ ((n + 2) p - 1) / n` and Robert Israel's
   sharper lower bound `2 (n + 2) p / (n + 1) - 1 ≤ t`.
2. Strict monotonicity of the solution `t(n, p)` in `p`.
3. Exact closed-form evaluations at `p = 1/2`, `p = (n+1)/(n+2)`, `n = 1`, and `n = 2`.

Source: https://mathoverflow.net/questions/187396
-/

namespace OMA.S_mo_187396_c2

/-- The geometric partial sum `∑_{i=0}^n x^i`. -/
def geomPartialSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), x ^ i

/-- The defining equation `(1 - p) ∑_{i=0}^n t^i = p ∑_{i=0}^n (1 - t)^i`. -/
def IsRoot (n : ℕ) (p t : ℝ) : Prop :=
  (1 - p) * geomPartialSum n t = p * geomPartialSum n (1 - t)

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∀ p : ℝ, (1 / 2 : ℝ) ≤ p → p ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2) →
      ∃! t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ IsRoot n p t) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ p t : ℝ, (1 / 2 : ℝ) ≤ p → p ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2) →
      0 ≤ t → t ≤ 1 → IsRoot n p t →
      p ≤ t ∧
      2 * ((n : ℝ) + 2) * p / ((n : ℝ) + 1) - 1 ≤ t ∧
      t ≤ (((n : ℝ) + 2) * p - 1) / (n : ℝ)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ p₁ p₂ t₁ t₂ : ℝ,
      (1 / 2 : ℝ) ≤ p₁ → p₁ < p₂ → p₂ ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2) →
      0 ≤ t₁ → t₁ ≤ 1 → IsRoot n p₁ t₁ →
      0 ≤ t₂ → t₂ ≤ 1 → IsRoot n p₂ t₂ →
      t₁ < t₂) ∧
    (∀ n : ℕ, 1 ≤ n →
      IsRoot n (1 / 2) (1 / 2) ∧
      IsRoot n (((n : ℝ) + 1) / ((n : ℝ) + 2)) 1) ∧
    (∀ p : ℝ, (1 / 2 : ℝ) ≤ p → p ≤ 2 / 3 →
      0 ≤ 3 * p - 1 ∧ 3 * p - 1 ≤ 1 ∧ IsRoot 1 p (3 * p - 1)) ∧
    (∀ p : ℝ, (1 / 2 : ℝ) < p → p ≤ 3 / 4 →
      let t := (2 * p + 1 - Real.sqrt (-3 + 28 * p - 28 * p ^ 2)) / (4 * p - 2)
      0 ≤ t ∧ t ≤ 1 ∧ IsRoot 2 p t) := by
  sorry

end OMA.S_mo_187396_c2
