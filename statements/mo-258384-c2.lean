-- corrects: mo-258384
import Mathlib

/-!
# Existence and uniqueness for a strongly monotone variational inequality

Let `K ⊆ ℝⁿ` be nonempty, closed, and convex, and let `F : K → ℝⁿ` be continuous and strongly
monotone, meaning `(x - y)ᵀ (F x - F y) ≥ α ‖x - y‖²` for all `x, y ∈ K` and some `α > 0`.
Then there exists a unique `x* ∈ K` such that `F(x*)ᵀ (x - x*) ≥ 0` for all `x ∈ K`.

What changed from `mo-258384`:
- Added the missing existence half of the question, combined with uniqueness as `∃!`.
- Added the implicit nonemptiness hypothesis `K.Nonempty` required for existence.

Conventions:
- `ℝⁿ` is modeled as `EuclideanSpace ℝ (Fin n)` with the standard Euclidean norm and real inner
  product `@inner ℝ _ _`.
- `F : K → ℝⁿ` is represented as a total map `F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`
  constrained only on `K` via `ContinuousOn F K` and the strong monotonicity hypothesis on `K`.
- The solution `x*` is required to lie in `K`, as implied by evaluating `F(x*)`.

Not covered:
- None beyond standard representation choices above.

Source: https://mathoverflow.net/questions/258384

Original statement by @Genbox (AI-generated with Claude Code, model claude-sonnet-5-5).
-/

namespace OMA.S_mo_258384_c2

theorem main : ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ),
    K.Nonempty → IsClosed K → Convex ℝ K → ContinuousOn F K → 0 < α →
    (∀ x ∈ K, ∀ y ∈ K, α * ‖x - y‖ ^ 2 ≤ @inner ℝ _ _ (x - y) (F x - F y)) →
    ∃! xstar, xstar ∈ K ∧ ∀ x ∈ K, 0 ≤ @inner ℝ _ _ (F xstar) (x - xstar) := by sorry

end OMA.S_mo_258384_c2
