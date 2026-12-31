-- corrects: arxiv-2201.00125
import Mathlib

/-!
# Fundamental inequality conjecture for Banach spaces

Conjecture 2.38 (`FUNDAMENTALINEQUALITY`) in arXiv:2201.00125.
Source: https://arxiv.org/abs/2201.00125
Credit: @yhay81 (correcting `arxiv-2201.00125`).

## What changed relative to `arxiv-2201.00125`

The parent statement was flagged in `content/open_review.json` (2026-11-30) because its
disproof used the degenerate dimension `d = 1` (`E = ℝ`) with `‖f‖ = ‖v‖ = 1` and
`|f(v)| = 1/2`, without excluding `d = 1` or enforcing `|f_j(v_j)| ≤ ‖f_j‖ ‖v_j‖`.

This corrected edition preserves `balanced` verbatim from `arxiv-2201.00125` and strengthens
the hypotheses of `main` to require `2 ≤ d`, `d < n`, strict positivity
`0 < a i ∧ 0 < b i ∧ 0 < c i`, and `c i ≤ a i * b i`. (The source's definition of a tight
ASF is `∑ j, f j x • v j = c₀ • x` for some nonzero scalar `c₀`.)

Remark: even under all of these hypotheses, the converse direction of Conjecture 2.38
fails for `𝕜 = ℝ`, `E = EuclideanSpace ℝ (Fin 2)` (`d = 2`), `n = 3`, `a = b = ![4, 1, 1]`,
and `c = ![16, 1, 1]` (satisfying `c i = a i * b i` and `a i = b i`). Taking `p = q = 1/2`
and `r = 1/4` gives `balanced 2 a p`, `balanced 2 b q`, and `balanced 2 c r` (and even
`p = q = r = 1/4` works), yet no tight ASF can satisfy `‖f 0‖ = ‖v 0‖ = 4` and
`‖f 1‖ = ‖v 1‖ = ‖f 2‖ = ‖v 2‖ = 1`: testing on a nonzero vector in `ker (f 0)` forces
`|c₀| ≤ 2`, after which testing on the Riesz vector of `f 0` forces `4 ‖f 0‖ ≤ |c₀| + 2 ≤ 4`,
contradicting `‖f 0‖ = 4`.
-/

namespace OMA.S_arxiv_2201_00125_c2
open scoped BigOperators

def balanced {n : ℕ} (d : ℕ) (v : Fin n → ℝ) (s : ℝ) : Prop :=
  ∀ i, (d:ℝ) * (v i)^s ≤ ∑ j, (v j)^s

theorem main : ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [FiniteDimensional 𝕜 E] (n d : ℕ),
    Module.finrank 𝕜 E = d → 2 ≤ d → d < n → ∀ a b c : Fin n → ℝ,
    (∀ i, 0 < a i ∧ 0 < b i ∧ 0 < c i ∧ c i ≤ a i * b i) →
    ((∃ (f : Fin n → E →L[𝕜] 𝕜) (v : Fin n → E) (c₀ : 𝕜), c₀ ≠ 0 ∧
      (∀ x : E, ∑ j, (f j x) • v j = c₀ • x) ∧
      ∀ j, ‖f j‖ = a j ∧ ‖v j‖ = b j ∧ ‖f j (v j)‖ = c j) ↔
      ∃ p q r : ℝ, 0 < p ∧ 0 < q ∧ 0 < r ∧
        balanced d a p ∧ balanced d b q ∧ balanced d c r) := by sorry

end OMA.S_arxiv_2201_00125_c2
