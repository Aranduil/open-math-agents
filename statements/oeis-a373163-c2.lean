-- corrects: oeis-a373163
import Mathlib

/-!
# A373163 and complete monotonicity of the complement (corrected edition)

Source: https://oeis.org/A373163 (comment by Clark Kimberling).
Credit: @yhay81

Correction of `oeis-a373163` (originally submitted by @Iraeeee): the OEIS entry notes that
"The first five fractions are 5/7, 21/26, 6/7, 55/62, 39/43; the sequence of fractions is
strictly increasing with limit 1" and conjectures "the sequence of fractions is completely
monotonic". The parent statement applied the decreasing convention `(-1)^k Δ^k f(n) ≥ 0`,
which fails trivially at `k = 1` because `f(3) > f(2)`. Since `f` increases to `1`, the
plausible intended reading of complete monotonicity is for the complement `g(n) = 1 - f(n)`:
`(-1)^k Δ^k (1 - f)(n) ≥ 0` for all `k ≥ 0` and `n ≥ 2` (equivalently `f(n) ≤ 1` and
`(-1)^(k-1) Δ^k f(n) ≥ 0` for all `k ≥ 1`, `n ≥ 2`).
-/

namespace OMA.S_oeis_a373163_c2

/-- The cosine series giving the fractions, defined on their OEIS domain n ≥ 2. -/
noncomputable def fraction (n : ℕ) : ℝ :=
  ∑' k : ℕ, Real.cos (2 * k * Real.pi / 3) / (n : ℝ) ^ k

theorem main : ∀ k n : ℕ, 2 ≤ n →
    0 ≤ (-1 : ℝ) ^ k * (fwdDiff 1)^[k] (fun m => 1 - fraction m) n := by
  sorry

end OMA.S_oeis_a373163_c2
